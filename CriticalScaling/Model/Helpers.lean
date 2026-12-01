import CriticalScaling.Model.Statement

namespace Refute2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Independence of blocks of the tape -/

def block (S : Set Index) : MeasurableSpace Tape :=
  ⨆ c ∈ S, MeasurableSpace.comap (fun ω : Tape => ω c) inferInstance

lemma block_le (S : Set Index) : block S ≤ (inferInstance : MeasurableSpace Tape) :=
  iSup₂_le fun c _ => (measurable_pi_apply c).comap_le

/-- A function of finitely many coordinates of a block is measurable for that block. -/
lemma block_measurable {β : Type*} [MeasurableSpace β] {S : Set Index} (F : Finset Index)
    (hF : ↑F ⊆ S) (f : Tape → β)
    (hf : ∀ ω ω' : Tape, (∀ c ∈ F, ω c = ω' c) → f ω = f ω') :
    Measurable[block S] f := by
  classical
  let res : Tape → (F → ℤ) := fun ω c => ω c.1
  let ext : (F → ℤ) → Tape := fun v c => if h : c ∈ F then v ⟨c, h⟩ else 0
  have hres : Measurable[block S] res := by
    apply @measurable_pi_lambda Tape F (fun _ => ℤ) (block S)
    intro c
    apply Measurable.of_comap_le
    exact le_iSup₂ (f := fun (c : Index) (_ : c ∈ S) =>
      MeasurableSpace.comap (fun ω : Tape => ω c) inferInstance) c.1 (hF c.2)
  have hg : Measurable (fun v => f (ext v)) := measurable_of_countable _
  have heq : f = (fun v => f (ext v)) ∘ res := by
    funext ω
    apply hf
    intro c hc
    simp [ext, res, hc]
  rw [heq]
  exact hg.comp hres

lemma split_lintegral (μ : Index → Measure ℤ) [∀ c, IsProbabilityMeasure (μ c)]
    {S T : Set Index} (hST : Disjoint S T) {f g : Tape → ℝ≥0∞}
    (hf : Measurable[block S] f) (hg : Measurable[block T] g) :
    (∫⁻ ω, f ω * g ω ∂Measure.infinitePi μ)
      = (∫⁻ ω, f ω ∂Measure.infinitePi μ) * ∫⁻ ω, g ω ∂Measure.infinitePi μ := by
  have coords : iIndepFun (fun (c : Index) (ω : Tape) => ω c) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have ind : Indep (block S) (block T) (Measure.infinitePi μ) :=
    indep_iSup_of_disjoint (fun c => (measurable_pi_apply c).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).mp coords) hST
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (block_le S) (block_le T) ind hf hg

/-! ### The first moment of the particle system -/

def weight (dx : ℝ) (x : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (3 * dx * x))

def total (dx : ℝ) (pop : Population) : ℝ≥0∞ := (pop.map (weight dx)).sum

def births (k : ℕ) (ω : Tape) (pop : Population) (i : ℤ) : ℕ :=
  ((List.range (pop.count i)).map fun a => (ω (k, i, a, false)).toNat).sum

lemma list_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ a ∈ Finset.range n, f a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma births_eq (k : ℕ) (ω : Tape) (pop : Population) (i : ℤ) :
    births k ω pop i = ∑ a ∈ Finset.range (pop.count i), (ω (k, i, a, false)).toNat :=
  list_range_sum _ _

lemma sum_map_flatMap (l : List ℤ) (g : ℤ → List ℤ) (w : ℤ → ℝ≥0∞) :
    ((l.flatMap g).map w).sum = (l.map fun i => ((g i).map w).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma total_update (dx : ℝ) (K k : ℕ) (ω : Tape) (pop : Population) :
    total dx (update K k ω pop) =
      ∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
        (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
          * weight dx (i + ω (k, i, a, true)) := by
  unfold total update
  rw [sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map, list_range_sum]
  change (∑ a ∈ Finset.range (min K (births k ω pop i)),
    weight dx (i + ω (k, i, a, true))) = _
  have : Finset.range (min K (births k ω pop i))
      = (Finset.range K).filter (fun a => a < births k ω pop i) := by
    ext a; simp
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp

lemma weight_add (dx : ℝ) (i j : ℤ) : weight dx (i + j) = weight dx i * weight dx j := by
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  push_cast; ring

lemma jump_moment {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) :
    (∫⁻ j, weight dx j ∂migrationLaw dt dx)
      ≤ ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2)) := by
  have hm : Measurable (gaussianJumpIndex dx) := by
    unfold gaussianJumpIndex; fun_prop
  unfold migrationLaw
  rw [lintegral_map (measurable_of_countable _) hm]
  have point : ∀ z : ℝ, weight dx (gaussianJumpIndex dx z)
      ≤ ENNReal.ofReal (Real.exp (3 * dx / 2) * Real.exp (3 * z)) := by
    intro z
    unfold weight gaussianJumpIndex
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := Int.floor_le (z / dx + 1 / 2)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 3 * dx)
    have e : 3 * dx * (z / dx + 1 / 2) = 3 * z + 3 * dx / 2 := by
      field_simp
    linarith
  refine le_trans (lintegral_mono point) ?_
  have integ : Integrable (fun z => Real.exp (3 * dx / 2) * Real.exp (3 * z))
      (gaussianReal 0 (Real.toNNReal dt)) :=
    (integrable_exp_mul_gaussianReal 3).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal integ
    (Eventually.of_forall fun z => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_const_mul]
  have mgf_eq : (∫ z, Real.exp (3 * z) ∂gaussianReal 0 (Real.toNNReal dt))
      = Real.exp (9 * dt / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal dt)) 3
    simp only [mgf, id_eq] at h
    rw [h, Real.coe_toNNReal _ hdt.le]
    congr 1; ring
  rw [mgf_eq, ← Real.exp_add, add_comm]

lemma offspring_moment (p : PMF ℕ) :
    (∫⁻ z, ((z.toNat : ℕ) : ℝ≥0∞) ∂(p.map (fun k : ℕ => (k : ℤ))).toMeasure)
      = ∑' k : ℕ, (k : ℝ≥0∞) * p k := by
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_countable']
  exact tsum_congr fun k => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    simp

section Moment

variable (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ)

lemma eval_lintegral (c : Index) (h : ℤ → ℝ≥0∞) :
    (∫⁻ ω, h (ω c) ∂tapeLaw r ν ε dt dx) = ∫⁻ z, h z ∂factorLaw r ν ε dt dx c := by
  have mp := measurePreserving_eval_infinitePi (factorLaw r ν ε dt dx) c
  exact mp.lintegral_comp (measurable_of_countable h)

/-- Expected total weight after one generation from a fixed population. -/
lemma one_step_fixed (hdt : 0 < dt) (hdx : 0 < dx) (K k : ℕ) (pop : Population) (m : ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m) :
    (∫⁻ ω, total dx (update K k ω pop) ∂tapeLaw r ν ε dt dx)
      ≤ m * ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2)) * total dx pop := by
  set M := ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2)) with hM
  set P := tapeLaw r ν ε dt dx with hP
  set F : ℤ → Finset Index := fun i =>
    (Finset.range (pop.count i)).image (fun a => (k, i, a, false)) with hF
  have hbirth : ∀ i, Measurable[block (F i : Set Index)] (fun ω => births k ω pop i) := by
    intro i
    apply block_measurable (F i) subset_rfl
    intro ω ω' h
    rw [births_eq, births_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [h (k, i, a, false) (Finset.mem_image_of_mem _ ha)]
  have hind : ∀ i a, Measurable[block (F i : Set Index)]
      (fun ω => if a < births k ω pop i then (1 : ℝ≥0∞) else 0) := fun i a =>
    (measurable_of_countable (fun n : ℕ => if a < n then (1 : ℝ≥0∞) else 0)).comp (hbirth i)
  have hjump : ∀ i a, Measurable[block ({(k, i, a, true)} : Set Index)]
      (fun ω : Tape => weight dx (i + ω (k, i, a, true))) := by
    intro i a
    apply block_measurable {(k, i, a, true)} (by simp)
    intro ω ω' h
    rw [h (k, i, a, true) (Finset.mem_singleton_self _)]
  have hterm : ∀ i a, Measurable (fun ω : Tape =>
      (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
        * weight dx (i + ω (k, i, a, true))) := fun i a =>
    ((hind i a).mono (block_le _) le_rfl).mul ((hjump i a).mono (block_le _) le_rfl)
  have each : ∀ i a, (∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
        * weight dx (i + ω (k, i, a, true)) ∂P)
      ≤ (∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P)
        * (weight dx i * M) := by
    intro i a
    have disj : Disjoint (F i : Set Index) ({(k, i, a, true)} : Set Index) := by
      rw [Set.disjoint_singleton_right]
      simp [hF]
    have s := split_lintegral (factorLaw r ν ε dt dx) disj (hind i a) (hjump i a)
    change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
    rw [s]
    refine mul_le_mul_right ?_ _
    rw [eval_lintegral r ν ε dt dx (k, i, a, true) (fun z => weight dx (i + z))]
    have law_eq : factorLaw r ν ε dt dx (k, i, a, true) = migrationLaw dt dx := by
      simp [factorLaw]
    rw [law_eq]
    simp only [weight_add]
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    exact mul_le_mul_right (jump_moment hdt hdx) _
  have count : ∀ i, (∑ a ∈ Finset.range K,
        ∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P)
      ≤ (pop.count i : ℝ≥0∞) * m := by
    intro i
    rw [← lintegral_finsetSum _ (fun a _ => (hind i a).mono (block_le _) le_rfl)]
    have le_births : ∀ ω : Tape,
        (∑ a ∈ Finset.range K, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0))
          ≤ ∑ a ∈ Finset.range (pop.count i), (((ω (k, i, a, false)).toNat : ℕ) : ℝ≥0∞) := by
      intro ω
      rw [← Nat.cast_sum, ← births_eq, Finset.sum_boole]
      have : ((Finset.range K).filter fun a => a < births k ω pop i).card
          ≤ births k ω pop i := by
        refine le_trans (Finset.card_le_card (t := Finset.range (births k ω pop i)) ?_)
          (by simp)
        intro a ha
        simp at ha ⊢
        exact ha.2
      exact_mod_cast this
    refine le_trans (lintegral_mono le_births) ?_
    rw [lintegral_finsetSum _ (fun a _ => by
      exact (measurable_of_countable (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞))).comp
        (measurable_pi_apply (k, i, a, false)))]
    have bound : ∀ a ∈ Finset.range (pop.count i),
        (∫⁻ ω, (((ω (k, i, a, false)).toNat : ℕ) : ℝ≥0∞) ∂P) ≤ m := by
      intro a _
      rw [eval_lintegral r ν ε dt dx (k, i, a, false)
        (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞))]
      have law_eq : factorLaw r ν ε dt dx (k, i, a, false)
          = ((ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx))).map
              (fun n : ℕ => (n : ℤ))).toMeasure := by
        simp [factorLaw]
      rw [law_eq, offspring_moment]
      exact hmean i
    refine le_trans (Finset.sum_le_sum bound) ?_
    simp
  simp only [total_update]
  rw [lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_sum _ (fun a _ => hterm i a))]
  have per : ∀ i ∈ pop.toFinset, (∫⁻ ω, ∑ a ∈ Finset.range K,
        (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
          * weight dx (i + ω (k, i, a, true)) ∂P)
      ≤ m * M * ((pop.count i : ℝ≥0∞) * weight dx i) := by
    intro i _
    rw [lintegral_finsetSum _ (fun a _ => hterm i a)]
    refine le_trans (Finset.sum_le_sum fun a _ => each i a) ?_
    rw [← Finset.sum_mul]
    refine le_trans (mul_le_mul_left (count i) _) (le_of_eq ?_)
    ring
  refine le_trans (Finset.sum_le_sum per) (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  unfold total
  rw [Finset.sum_list_map_count]
  simp [nsmul_eq_mul]

lemma population_measurable (K : ℕ) : ∀ k : ℕ, ∀ l : Population,
    MeasurableSet[block {c : Index | c.1 < k}] {ω : Tape | population K ω k = l} := by
  letI : MeasurableSpace Population := ⊤
  intro k
  induction k with
  | zero =>
      intro l
      by_cases h : List.replicate K (0 : ℤ) = l
      · have : {ω : Tape | population K ω 0 = l} = univ := by
          ext ω; simp [population, h]
        rw [this]; exact MeasurableSet.univ
      · have : {ω : Tape | population K ω 0 = l} = ∅ := by
          ext ω; simp [population, h]
        rw [this]; exact @MeasurableSet.empty _ (block _)
  | succ k ih =>
      intro l
      have mono : block {c : Index | c.1 < k} ≤ block {c : Index | c.1 < k + 1} :=
        biSup_mono fun c (hc : c.1 < k) => Nat.lt_succ_of_lt hc
      have decomp : {ω : Tape | population K ω (k + 1) = l}
          = ⋃ p : Population, {ω | population K ω k = p} ∩ {ω | update K k ω p = l} := by
        ext ω
        simp [population]
      rw [decomp]
      refine @MeasurableSet.iUnion Tape Population (block {c : Index | c.1 < k + 1}) _ _
        (fun p => ?_)
      refine @MeasurableSet.inter Tape (block {c : Index | c.1 < k + 1}) _ _ (mono _ (ih p)) ?_
      have um : Measurable[block {c : Index | c.1 < k + 1}]
          (fun ω => update K k ω p) := by
        classical
        set F : Finset Index :=
          p.toFinset.biUnion fun i =>
            (Finset.range (p.count i)).image (fun a => (k, i, a, false))
              ∪ (Finset.range K).image (fun a => (k, i, a, true)) with hF
        apply block_measurable F
        · intro c hc
          simp [hF] at hc
          obtain ⟨i, _, h⟩ := hc
          rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> simp
        · intro ω ω' h
          unfold update
          rw [List.flatMap_def, List.flatMap_def]
          congr 1
          apply List.map_congr_left
          intro i hi
          have hi' : i ∈ p.toFinset := Finset.mem_toList.mp hi
          have hb : ((List.range (p.count i)).map fun a => (ω (k, i, a, false)).toNat)
              = (List.range (p.count i)).map fun a => (ω' (k, i, a, false)).toNat := by
            apply List.map_congr_left
            intro a ha
            rw [h (k, i, a, false)]
            exact Finset.mem_biUnion.mpr ⟨i, hi', Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (List.mem_range.mp ha)))⟩
          simp only [hb]
          apply List.map_congr_left
          intro a ha
          rw [h (k, i, a, true)]
          have haK : a < K := lt_of_lt_of_le (List.mem_range.mp ha) (min_le_left _ _)
          exact Finset.mem_biUnion.mpr ⟨i, hi', Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr haK))⟩
      exact um (MeasurableSpace.measurableSet_top (s := {l}))

/-- One generation multiplies the expected weight by at most the mean times the jump moment. -/
lemma one_step (hdt : 0 < dt) (hdx : 0 < dx) (K k : ℕ) (m : ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m) :
    (∫⁻ ω, total dx (population K ω (k + 1)) ∂tapeLaw r ν ε dt dx)
      ≤ m * ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2))
        * ∫⁻ ω, total dx (population K ω k) ∂tapeLaw r ν ε dt dx := by
  classical
  set C := m * ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2)) with hC
  set P := tapeLaw r ν ε dt dx with hP
  set E : Population → Set Tape := fun l => {ω | population K ω k = l} with hE
  have Em : ∀ l, MeasurableSet (E l) := fun l =>
    block_le _ _ (population_measurable K k l)
  have ind_block : ∀ l, Measurable[block {c : Index | c.1 < k}]
      ((E l).indicator (fun _ => (1 : ℝ≥0∞))) := fun l =>
    measurable_const.indicator (population_measurable K k l)
  have upd_block : ∀ l, Measurable[block {c : Index | c.1 = k}]
      (fun ω => total dx (update K k ω l)) := by
    intro l
    set F : Finset Index :=
      l.toFinset.biUnion fun i =>
        (Finset.range (l.count i)).image (fun a => (k, i, a, false))
          ∪ (Finset.range K).image (fun a => (k, i, a, true)) with hF
    apply block_measurable F
    · intro c hc
      simp [hF] at hc
      obtain ⟨i, _, h⟩ := hc
      rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> simp
    · intro ω ω' h
      rw [total_update, total_update]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a ha => ?_
      have hb : births k ω l i = births k ω' l i := by
        rw [births_eq, births_eq]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [h (k, i, b, false)]
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hb)⟩
      rw [hb, h (k, i, a, true)]
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ha)⟩
  have disj : Disjoint {c : Index | c.1 < k} {c : Index | c.1 = k} := by
    rw [Set.disjoint_left]
    intro c (h1 : c.1 < k) (h2 : c.1 = k)
    omega
  -- decompose according to the population at generation k
  have decomp : ∀ (f : Population → Tape → ℝ≥0∞) (ω : Tape),
      (∑' l, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * f l ω) = f (population K ω k) ω := by
    intro f ω
    rw [tsum_eq_single (population K ω k)]
    · simp [hE]
    · intro l hl
      have : ω ∉ E l := fun h => hl (Eq.symm h)
      simp [this]
  have lhs : (∫⁻ ω, total dx (population K ω (k + 1)) ∂P)
      = ∑' l, ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω
          * total dx (update K k ω l) ∂P := by
    refine Eq.trans (lintegral_congr fun ω => ?_)
      (lintegral_tsum (fun l => ?_))
    · rw [decomp (fun l ω => total dx (update K k ω l)) ω]
      rfl
    · exact (Measurable.mul ((ind_block l).mono (block_le _) le_rfl)
        ((upd_block l).mono (block_le _) le_rfl)).aemeasurable
  have rhs : (∫⁻ ω, total dx (population K ω k) ∂P)
      = ∑' l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * total dx l := by
    have h : ∀ l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * total dx l
        = ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * total dx l ∂P := fun l =>
      (lintegral_mul_const _ ((ind_block l).mono (block_le _) le_rfl)).symm
    simp only [h]
    refine Eq.trans (lintegral_congr fun ω => (decomp (fun l _ => total dx l) ω).symm)
      (lintegral_tsum (fun l => ?_))
    exact (Measurable.mul_const ((ind_block l).mono (block_le _) le_rfl) _).aemeasurable
  rw [lhs, rhs, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  have s := split_lintegral (factorLaw r ν ε dt dx) disj (ind_block l) (upd_block l)
  change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
  rw [s]
  refine le_trans (mul_le_mul_right
    (one_step_fixed r ν ε dt dx hdt hdx K k l m hmean) _) (le_of_eq ?_)
  rw [← hC]; ring

end Moment

end

end Refute2105

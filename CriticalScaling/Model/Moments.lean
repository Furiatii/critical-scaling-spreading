import CriticalScaling.Model.Helpers

/-! First moments of the capped process, with sites erased at chosen times. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open Refute2105 (block block_le block_measurable split_lintegral births births_eq
  list_range_sum sum_map_flatMap eval_lintegral offspring_moment)
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

def totalW (w : ℤ → ℝ≥0∞) (pop : Population) : ℝ≥0∞ := (pop.map w).sum

def cnt (j : ℤ) (pop : Population) : ℝ≥0∞ := (pop.count j : ℝ≥0∞)

lemma totalW_eq_sum (w : ℤ → ℝ≥0∞) (pop : Population) :
    totalW w pop = ∑ i ∈ pop.toFinset, cnt i pop * w i := by
  unfold totalW cnt
  rw [Finset.sum_list_map_count]
  simp [nsmul_eq_mul]

lemma cnt_eq_totalW (j : ℤ) (pop : Population) :
    cnt j pop = totalW (fun i => if i = j then 1 else 0) pop := by
  unfold cnt totalW
  induction pop with
  | nil => simp
  | cons a l ih =>
      rw [List.count_cons, List.map_cons, List.sum_cons, ← ih]
      by_cases h : a = j
      · simp [h, add_comm]
      · simp [h]

lemma totalW_update (w : ℤ → ℝ≥0∞) (K k : ℕ) (ω : Tape) (pop : Population) :
    totalW w (update K k ω pop) =
      ∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
        (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
          * w (i + ω (k, i, a, true)) := by
  unfold totalW update
  rw [sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map, list_range_sum]
  change (∑ a ∈ Finset.range (min K (births k ω pop i)),
    w (i + ω (k, i, a, true))) = _
  have : Finset.range (min K (births k ω pop i))
      = (Finset.range K).filter (fun a => a < births k ω pop i) := by
    ext a; simp
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp

section

variable (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ)

/-- Expected weight after one generation from a fixed population, keeping the cap. -/
lemma capped_step (K k : ℕ) (pop : Population) (w : ℤ → ℝ≥0∞) (m : ℤ → ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m i) :
    (∫⁻ ω, totalW w (update K k ω pop) ∂tapeLaw r ν ε dt dx)
      ≤ ∑ i ∈ pop.toFinset, min (K : ℝ≥0∞) (cnt i pop * m i)
          * ∫⁻ j, w (i + j) ∂migrationLaw dt dx := by
  set P := tapeLaw r ν ε dt dx with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; unfold tapeLaw; infer_instance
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
      (fun ω : Tape => w (i + ω (k, i, a, true))) := by
    intro i a
    apply block_measurable {(k, i, a, true)} (by simp)
    intro ω ω' h
    rw [h (k, i, a, true) (Finset.mem_singleton_self _)]
  have hterm : ∀ i a, Measurable (fun ω : Tape =>
      (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
        * w (i + ω (k, i, a, true))) := fun i a =>
    ((hind i a).mono (block_le _) le_rfl).mul ((hjump i a).mono (block_le _) le_rfl)
  have each : ∀ i a, (∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
        * w (i + ω (k, i, a, true)) ∂P)
      = (∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P)
        * ∫⁻ j, w (i + j) ∂migrationLaw dt dx := by
    intro i a
    have disj : Disjoint (F i : Set Index) ({(k, i, a, true)} : Set Index) := by
      rw [Set.disjoint_singleton_right]
      simp [hF]
    have s := split_lintegral (factorLaw r ν ε dt dx) disj (hind i a) (hjump i a)
    change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
    rw [s]
    congr 1
    rw [hP, eval_lintegral r ν ε dt dx (k, i, a, true) (fun z => w (i + z))]
    have law_eq : factorLaw r ν ε dt dx (k, i, a, true) = migrationLaw dt dx := by
      simp [factorLaw]
    rw [law_eq]
  have count : ∀ i, (∑ a ∈ Finset.range K,
        ∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P)
      ≤ min (K : ℝ≥0∞) (cnt i pop * m i) := by
    intro i
    rw [← lintegral_finsetSum _ (fun a _ => (hind i a).mono (block_le _) le_rfl)]
    refine le_min ?_ ?_
    · refine le_trans (lintegral_mono (g := fun _ => (K : ℝ≥0∞)) fun ω => ?_) ?_
      · refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞))
          fun a _ => by split <;> simp) ?_
        simp
      · simp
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
        (∫⁻ ω, (((ω (k, i, a, false)).toNat : ℕ) : ℝ≥0∞) ∂P) ≤ m i := by
      intro a _
      rw [hP, eval_lintegral r ν ε dt dx (k, i, a, false)
        (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞))]
      have law_eq : factorLaw r ν ε dt dx (k, i, a, false)
          = ((ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx))).map
              (fun n : ℕ => (n : ℤ))).toMeasure := by
        simp [factorLaw]
      rw [law_eq, offspring_moment]
      exact hmean i
    refine le_trans (Finset.sum_le_sum bound) ?_
    simp [cnt]
  simp only [totalW_update]
  rw [lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_sum _ (fun a _ => hterm i a))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_finsetSum _ (fun a _ => hterm i a)]
  simp only [each]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (count i) _

/-! ### The erased process -/

variable (A : ℕ → ℤ → Prop) [∀ k, DecidablePred (A k)]

def popK (K : ℕ) (ω : Tape) : ℕ → Population
  | 0 => (List.replicate K (0 : ℤ)).filter fun j => decide (A 0 j)
  | k + 1 => (update K k ω (popK K ω k)).filter fun j => decide (A (k + 1) j)

lemma popK_measurable (K : ℕ) : ∀ k : ℕ, ∀ l : Population,
    MeasurableSet[block {c : Index | c.1 < k}] {ω : Tape | popK A K ω k = l} := by
  intro k
  induction k with
  | zero =>
      intro l
      by_cases h : (List.replicate K (0 : ℤ)).filter (fun j => decide (A 0 j)) = l
      · have : {ω : Tape | popK A K ω 0 = l} = univ := by
          ext ω; simp [popK, h]
        rw [this]; exact MeasurableSet.univ
      · have : {ω : Tape | popK A K ω 0 = l} = ∅ := by
          ext ω; simp [popK, h]
        rw [this]; exact @MeasurableSet.empty _ (block _)
  | succ k ih =>
      intro l
      have mono : block {c : Index | c.1 < k} ≤ block {c : Index | c.1 < k + 1} :=
        biSup_mono fun c (hc : c.1 < k) => Nat.lt_succ_of_lt hc
      have decomp : {ω : Tape | popK A K ω (k + 1) = l}
          = ⋃ p : Population, {ω | popK A K ω k = p} ∩
              {ω | (update K k ω p).filter (fun j => decide (A (k + 1) j)) = l} := by
        ext ω
        simp [popK]
      rw [decomp]
      refine @MeasurableSet.iUnion Tape Population (block {c : Index | c.1 < k + 1}) _ _
        (fun p => ?_)
      refine @MeasurableSet.inter Tape (block {c : Index | c.1 < k + 1}) _ _ (mono _ (ih p)) ?_
      letI : MeasurableSpace Population := ⊤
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
      exact um (MeasurableSpace.measurableSet_top
        (s := {q : Population | q.filter (fun j => decide (A (k + 1) j)) = l}))

/-- Any function of the erased population is measurable. -/
lemma popK_fun_measurable (K k : ℕ) (f : Population → ℝ≥0∞) :
    Measurable (fun ω => f (popK A K ω k)) := by
  letI : MeasurableSpace Population := ⊤
  have pm : Measurable (fun ω : Tape => popK A K ω k) :=
    measurable_to_countable' fun l => block_le _ _ (popK_measurable A K k l)
  exact (measurable_from_top (f := f)).comp pm

lemma step_measurable (K k : ℕ) (w : ℤ → ℝ≥0∞) :
    Measurable (fun ω => totalW w (update K k ω (popK A K ω k))) := by
  letI : MeasurableSpace Population := ⊤
  have pm : Measurable (fun ω : Tape => popK A K ω (k + 1)) :=
    measurable_to_countable' fun l => block_le _ _ (popK_measurable A K (k + 1) l)
  have fixed : ∀ l, Measurable (fun ω => totalW w (update K k ω l)) := by
    intro l
    simp only [totalW_update]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.mul ?_ ?_
    · have : Measurable (fun ω => births k ω l i) := by
        simp only [births_eq]
        refine Finset.measurable_sum _ fun b _ => ?_
        exact (measurable_of_countable (fun z : ℤ => z.toNat)).comp
          (measurable_pi_apply (k, i, b, false))
      exact (measurable_of_countable (fun n : ℕ => if a < n then (1 : ℝ≥0∞) else 0)).comp this
    · exact (measurable_of_countable (fun z : ℤ => w (i + z))).comp
        (measurable_pi_apply (k, i, a, true))
  have qm : Measurable (fun ω : Tape => popK A K ω k) :=
    measurable_to_countable' fun l => block_le _ _ (popK_measurable A K k l)
  have joint : Measurable (fun p : Population × Tape => totalW w (update K k p.2 p.1)) :=
    measurable_from_prod_countable_right fixed
  exact joint.comp (qm.prodMk measurable_id)

/-- Expected weight before erasing, in terms of the expected counts one generation before. -/
lemma erased_step (K k : ℕ) (w : ℤ → ℝ≥0∞) (m : ℤ → ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m i) :
    (∫⁻ ω, totalW w (update K k ω (popK A K ω k)) ∂tapeLaw r ν ε dt dx)
      ≤ ∑' i : ℤ, min (K : ℝ≥0∞)
          ((∫⁻ ω, cnt i (popK A K ω k) ∂tapeLaw r ν ε dt dx) * m i)
          * ∫⁻ j, w (i + j) ∂migrationLaw dt dx := by
  classical
  set P := tapeLaw r ν ε dt dx with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; unfold tapeLaw; infer_instance
  set W : ℤ → ℝ≥0∞ := fun i => ∫⁻ j, w (i + j) ∂migrationLaw dt dx with hW
  set E : Population → Set Tape := fun l => {ω | popK A K ω k = l} with hE
  have ind_block : ∀ l, Measurable[block {c : Index | c.1 < k}]
      ((E l).indicator (fun _ => (1 : ℝ≥0∞))) := fun l =>
    measurable_const.indicator (popK_measurable A K k l)
  have upd_block : ∀ l, Measurable[block {c : Index | c.1 = k}]
      (fun ω => totalW w (update K k ω l)) := by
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
      rw [totalW_update, totalW_update]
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
  have decomp : ∀ (f : Population → Tape → ℝ≥0∞) (ω : Tape),
      (∑' l, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * f l ω) = f (popK A K ω k) ω := by
    intro f ω
    rw [tsum_eq_single (popK A K ω k)]
    · simp [hE]
    · intro l hl
      have : ω ∉ E l := fun h => hl (Eq.symm h)
      simp [this]
  set G : Population → ℝ≥0∞ := fun l =>
    ∑' i : ℤ, min (K : ℝ≥0∞) (cnt i l * m i) * W i with hG
  have fixed : ∀ l, (∫⁻ ω, totalW w (update K k ω l) ∂P) ≤ G l := by
    intro l
    refine le_trans (capped_step r ν ε dt dx K k l w m hmean) ?_
    exact ENNReal.sum_le_tsum _
  have lhs : (∫⁻ ω, totalW w (update K k ω (popK A K ω k)) ∂P)
      = ∑' l, ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω
          * totalW w (update K k ω l) ∂P := by
    refine Eq.trans (lintegral_congr fun ω => ?_)
      (lintegral_tsum (fun l => ?_))
    · rw [decomp (fun l ω => totalW w (update K k ω l)) ω]
    · exact (Measurable.mul ((ind_block l).mono (block_le _) le_rfl)
        ((upd_block l).mono (block_le _) le_rfl)).aemeasurable
  have rhs : (∫⁻ ω, G (popK A K ω k) ∂P)
      = ∑' l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * G l := by
    have h : ∀ l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * G l
        = ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * G l ∂P := fun l =>
      (lintegral_mul_const _ ((ind_block l).mono (block_le _) le_rfl)).symm
    simp only [h]
    refine Eq.trans (lintegral_congr fun ω => (decomp (fun l _ => G l) ω).symm)
      (lintegral_tsum (fun l => ?_))
    exact (Measurable.mul_const ((ind_block l).mono (block_le _) le_rfl) _).aemeasurable
  have first : (∫⁻ ω, totalW w (update K k ω (popK A K ω k)) ∂P)
      ≤ ∫⁻ ω, G (popK A K ω k) ∂P := by
    rw [lhs, rhs]
    refine ENNReal.tsum_le_tsum fun l => ?_
    have s := split_lintegral (factorLaw r ν ε dt dx) disj (ind_block l) (upd_block l)
    change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
    rw [s]
    exact mul_le_mul_right (fixed l) _
  refine le_trans first ?_
  have meas : ∀ i : ℤ, Measurable (fun ω => cnt i (popK A K ω k)) := fun i =>
    popK_fun_measurable A K k (cnt i)
  simp only [hG]
  rw [lintegral_tsum (fun i => ((measurable_const.min ((meas i).mul_const _)).mul_const
    _).aemeasurable)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_mul_const _ (show Measurable fun ω =>
    min (K : ℝ≥0∞) (cnt i (popK A K ω k) * m i) from
    measurable_const.min ((meas i).mul_const _))]
  refine mul_le_mul_left (le_min ?_ ?_) _
  · exact le_trans (lintegral_mono fun ω => min_le_left _ _) (by simp)
  · refine le_trans (lintegral_mono fun ω => min_le_right _ _) (le_of_eq ?_)
    exact lintegral_mul_const _ (meas i)

/-- If nothing is ever erased, the erased process is the real one. -/
lemma popK_eq_population (K n : ℕ) (ω : Tape) (h0 : A 0 0)
    (h : ∀ k < n, ∀ j : ℤ, ¬ A (k + 1) j → j ∉ update K k ω (popK A K ω k)) :
    popK A K ω n = population K ω n := by
  induction n with
  | zero =>
      simp only [popK, population]
      apply List.filter_eq_self.mpr
      intro a ha
      rw [List.eq_of_mem_replicate ha]
      simpa using h0
  | succ n ih =>
      have prev := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
      simp only [popK, population]
      rw [← prev]
      apply List.filter_eq_self.mpr
      intro a ha
      by_contra hc
      exact h n (Nat.lt_succ_self n) a (by simpa using hc) ha

end

end

end Lip2105

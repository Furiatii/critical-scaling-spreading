import CriticalScaling.Counterexamples.MovingLine

/-! The capped population's first-moment bound for a general weight at the arrival site. -/

namespace Refute2105

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2105_06985
open scoped ENNReal BigOperators

noncomputable section

def weightedTotal (w : ℤ → ℝ≥0∞) (pop : Population) : ℝ≥0∞ := (pop.map w).sum

lemma weightedTotal_update (w : ℤ → ℝ≥0∞) (K k : ℕ) (ω : Tape) (pop : Population) :
    weightedTotal w (update K k ω pop) =
      ∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
        (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) *
          w (i + ω (k, i, a, true)) := by
  unfold weightedTotal update
  rw [sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map, list_range_sum]
  change (∑ a ∈ Finset.range (min K (births k ω pop i)), w (i + ω (k, i, a, true))) = _
  have hrange : Finset.range (min K (births k ω pop i)) =
      (Finset.range K).filter (fun a => a < births k ω pop i) := by
    ext a; simp
  rw [hrange, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp

section

variable (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ)

lemma weighted_step_fixed (K k : ℕ) (pop : Population) (w m b : ℤ → ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m i)
    (harrival : ∀ i, (∫⁻ z, w (i+z) ∂migrationLaw dt dx) ≤ b i) :
    (∫⁻ ω, weightedTotal w (update K k ω pop) ∂tapeLaw r ν ε dt dx) ≤
      weightedTotal (fun i => m i * b i) pop := by
  set P := tapeLaw r ν ε dt dx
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
      ≤ (∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P) * b i := by
    intro i a
    have disj : Disjoint (F i : Set Index) ({(k, i, a, true)} : Set Index) := by
      rw [Set.disjoint_singleton_right]
      simp [hF]
    have s := split_lintegral (factorLaw r ν ε dt dx) disj (hind i a) (hjump i a)
    change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
    rw [s]
    refine mul_le_mul_right ?_ _
    rw [eval_lintegral r ν ε dt dx (k, i, a, true) (fun z => w (i + z))]
    simpa [factorLaw] using harrival i
  have count : ∀ i, (∑ a ∈ Finset.range K,
        ∫⁻ ω, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) ∂P)
      ≤ (pop.count i : ℝ≥0∞) * m i := by
    intro i
    rw [← lintegral_finsetSum _ (fun a _ => (hind i a).mono (block_le _) le_rfl)]
    have le_births : ∀ ω : Tape,
        (∑ a ∈ Finset.range K, (if a < births k ω pop i then (1 : ℝ≥0∞) else 0))
          ≤ ∑ a ∈ Finset.range (pop.count i), (((ω (k, i, a, false)).toNat : ℕ) : ℝ≥0∞) := by
      intro ω
      rw [← Nat.cast_sum, ← births_eq, Finset.sum_boole]
      have hcard : ((Finset.range K).filter fun a => a < births k ω pop i).card
          ≤ births k ω pop i := by
        refine le_trans (Finset.card_le_card (t := Finset.range (births k ω pop i)) ?_)
          (by simp)
        intro a ha
        simp at ha ⊢
        exact ha.2
      exact_mod_cast hcard
    refine le_trans (lintegral_mono le_births) ?_
    rw [lintegral_finsetSum _ (fun a _ => by
      exact (measurable_of_countable (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞))).comp
        (measurable_pi_apply (k, i, a, false)))]
    have bound : ∀ a ∈ Finset.range (pop.count i),
        (∫⁻ ω, (((ω (k, i, a, false)).toNat : ℕ) : ℝ≥0∞) ∂P) ≤ m i := by
      intro a _
      rw [eval_lintegral r ν ε dt dx (k, i, a, false)
        (fun z : ℤ => ((z.toNat : ℕ) : ℝ≥0∞))]
      have law_eq : factorLaw r ν ε dt dx (k, i, a, false)
          = ((ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx))).map
              (fun n : ℕ => (n : ℤ))).toMeasure := by simp [factorLaw]
      rw [law_eq, offspring_moment]
      exact hmean i
    refine le_trans (Finset.sum_le_sum bound) ?_
    simp
  simp only [weightedTotal_update]
  rw [lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_sum _ (fun a _ => hterm i a))]
  have per : ∀ i ∈ pop.toFinset, (∫⁻ ω, ∑ a ∈ Finset.range K,
        (if a < births k ω pop i then (1 : ℝ≥0∞) else 0) *
          w (i + ω (k, i, a, true)) ∂P)
      ≤ (pop.count i : ℝ≥0∞) * (m i * b i) := by
    intro i _
    rw [lintegral_finsetSum _ (fun a _ => hterm i a)]
    refine le_trans (Finset.sum_le_sum fun a _ => each i a) ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_left (count i) _
  refine (Finset.sum_le_sum per).trans (le_of_eq ?_)
  unfold weightedTotal
  rw [Finset.sum_list_map_count]
  simp [nsmul_eq_mul]

lemma weighted_step (K k : ℕ) (w m b : ℤ → ℝ≥0∞)
    (hmean : ∀ i : ℤ, (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ m i)
    (harrival : ∀ i, (∫⁻ z, w (i+z) ∂migrationLaw dt dx) ≤ b i) :
    (∫⁻ ω, weightedTotal w (population K ω (k + 1)) ∂tapeLaw r ν ε dt dx) ≤
      ∫⁻ ω, weightedTotal (fun i => m i * b i) (population K ω k) ∂
        tapeLaw r ν ε dt dx := by
  classical
  let current := weightedTotal (fun i => m i * b i)
  set P := tapeLaw r ν ε dt dx
  set E : Population → Set Tape := fun l => {ω | population K ω k = l} with hE
  have ind_block : ∀ l, Measurable[block {c : Index | c.1 < k}]
      ((E l).indicator (fun _ => (1 : ℝ≥0∞))) := fun l =>
    measurable_const.indicator (population_measurable K k l)
  have upd_block : ∀ l, Measurable[block {c : Index | c.1 = k}]
      (fun ω => weightedTotal w (update K k ω l)) := by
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
      rw [weightedTotal_update, weightedTotal_update]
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
      (∑' l, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * f l ω) = f (population K ω k) ω := by
    intro f ω
    rw [tsum_eq_single (population K ω k)]
    · simp [hE]
    · intro l hl
      have h : ω ∉ E l := fun h => hl (Eq.symm h)
      simp [h]
  have lhs : (∫⁻ ω, weightedTotal w (population K ω (k + 1)) ∂P)
      = ∑' l, ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω
          * weightedTotal w (update K k ω l) ∂P := by
    refine Eq.trans (lintegral_congr fun ω => ?_) (lintegral_tsum (fun l => ?_))
    · rw [decomp (fun l ω => weightedTotal w (update K k ω l)) ω]
      rfl
    · exact (Measurable.mul ((ind_block l).mono (block_le _) le_rfl)
        ((upd_block l).mono (block_le _) le_rfl)).aemeasurable
  have rhs : (∫⁻ ω, current (population K ω k) ∂P)
      = ∑' l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * current l := by
    have h : ∀ l, (∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) * current l
        = ∫⁻ ω, (E l).indicator (fun _ => (1 : ℝ≥0∞)) ω * current l ∂P := fun l =>
      (lintegral_mul_const _ ((ind_block l).mono (block_le _) le_rfl)).symm
    simp only [h]
    refine Eq.trans (lintegral_congr fun ω => (decomp (fun l _ => current l) ω).symm)
      (lintegral_tsum (fun l => ?_))
    exact (Measurable.mul_const ((ind_block l).mono (block_le _) le_rfl) _).aemeasurable
  change (∫⁻ ω, weightedTotal w (population K ω (k+1)) ∂P)
    ≤ ∫⁻ ω, current (population K ω k) ∂P
  rw [lhs, rhs]
  refine ENNReal.tsum_le_tsum fun l => ?_
  have s := split_lintegral (factorLaw r ν ε dt dx) disj (ind_block l) (upd_block l)
  change (∫⁻ ω, _ * _ ∂P) = (∫⁻ ω, _ ∂P) * (∫⁻ ω, _ ∂P) at s
  rw [s]
  exact mul_le_mul_right (weighted_step_fixed r ν ε dt dx K k l w m b hmean harrival) _

end

end

end Refute2105

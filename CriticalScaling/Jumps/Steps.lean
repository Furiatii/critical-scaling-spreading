import CriticalScaling.Model.Kernel

/-! Tools for the lower bound: one generation concentrates, the offspring can be truncated,
and a few jumps reach any nearby site with a controlled probability. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open Refute2105 (births births_eq)
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Chebyshev on finitely many coordinates of the tape -/

lemma cheb (μ : Index → Measure ℤ) [∀ c, IsProbabilityMeasure (μ c)]
    (F : Finset Index) (φ : Index → ℤ → ℝ) (B : ℝ)
    (h0 : ∀ c y, 0 ≤ φ c y) (h1 : ∀ c y, φ c y ≤ B)
    {E ξ : ℝ} (hE : 0 < E) (hξ : 0 < ξ) (mean : E ≤ ∑ c ∈ F, ∫ y, φ c y ∂μ c) :
    Measure.infinitePi μ {ω | (∑ c ∈ F, φ c (ω c)) < (1 - ξ) * E}
      ≤ ENNReal.ofReal (B / (ξ ^ 2 * E)) := by
  set P := Measure.infinitePi μ with hP
  set X : Index → Tape → ℝ := fun c ω => φ c (ω c) with hX
  have B0 : 0 ≤ B := le_trans (h0 (0, 0, 0, false) 0) (h1 _ 0)
  have meas : ∀ c, Measurable (X c) := fun c =>
    (measurable_of_countable (φ c)).comp (measurable_pi_apply c)
  have bound : ∀ c ω, ‖X c ω‖ ≤ B := by
    intro c ω
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]
    exact h1 _ _
  have L2 : ∀ c, MemLp (X c) 2 P := fun c =>
    MemLp.of_bound (meas c).aestronglyMeasurable B (Eventually.of_forall (bound c))
  have ind : iIndepFun X P :=
    iIndepFun_infinitePi (P := μ) (X := φ) (fun c => measurable_of_countable (φ c))
  have means : ∀ c, (∫ ω, X c ω ∂P) = ∫ y, φ c y ∂μ c := by
    intro c
    have mp := measurePreserving_eval_infinitePi μ c
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
      (measurable_of_countable (φ c)).aestronglyMeasurable]
  set S : Tape → ℝ := ∑ c ∈ F, X c with hS
  have Sapply : ∀ ω, S ω = ∑ c ∈ F, φ c (ω c) := fun ω => by
    simp [hS, hX, Finset.sum_apply]
  have SL2 : MemLp S 2 P := memLp_finsetSum' F fun c _ => L2 c
  set mS := ∑ c ∈ F, ∫ y, φ c y ∂μ c with hmS
  have ES : (∫ ω, S ω ∂P) = mS := by
    simp only [Sapply]
    rw [integral_finsetSum _ (fun c _ => (L2 c).integrable one_le_two)]
    exact Finset.sum_congr rfl fun c _ => means c
  have var : variance S P ≤ B * mS := by
    rw [hS, IndepFun.variance_sum (fun c _ => L2 c)
      (fun i _ j _ hij => ind.indepFun hij), hmS, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (variance_le_expectation_sq (meas c).aestronglyMeasurable) ?_
    rw [← means c, ← integral_const_mul]
    have sqi : Integrable (fun ω => X c ω ^ 2) P := (L2 c).integrable_sq
    refine integral_mono sqi (((L2 c).integrable one_le_two).const_mul B) fun ω => ?_
    have a := h0 c (ω c)
    have b := h1 c (ω c)
    show φ c (ω c) ^ 2 ≤ B * φ c (ω c)
    rw [sq]
    exact mul_le_mul_of_nonneg_right b a
  have mSpos : 0 < mS := lt_of_lt_of_le hE mean
  have c0 : 0 < ξ * mS := mul_pos hξ mSpos
  have sub : {ω | (∑ c ∈ F, φ c (ω c)) < (1 - ξ) * E}
      ⊆ {ω | ξ * mS ≤ |S ω - ∫ ω, S ω ∂P|} := by
    intro ω hω
    show ξ * mS ≤ |S ω - ∫ ω, S ω ∂P|
    rw [ES, Sapply, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have hω' : (∑ c ∈ F, φ c (ω c)) < (1 - ξ) * E := hω
    have : (1 - ξ) * E ≤ mS - ξ * mS := by
      rcases le_total ξ 1 with k | k
      · have := mul_le_mul_of_nonneg_left mean (show 0 ≤ 1 - ξ by linarith)
        linarith
      · have a : (1 - ξ) * E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hE.le
        have s0 : 0 ≤ ∑ c ∈ F, φ c (ω c) := Finset.sum_nonneg fun c _ => h0 _ _
        linarith
    linarith
  refine le_trans (measure_mono sub) (le_trans (meas_ge_le_variance_div_sq SL2 c0) ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have ξ2 : 0 < ξ ^ 2 := pow_pos hξ 2
  have first : variance S P / (ξ * mS) ^ 2 ≤ B * mS / (ξ * mS) ^ 2 :=
    div_le_div_of_nonneg_right var (sq_nonneg _)
  have e : B * mS / (ξ * mS) ^ 2 = B / (ξ ^ 2 * mS) := by
    field_simp
  refine le_trans first (e ▸ ?_)
  exact div_le_div_of_nonneg_left B0 (mul_pos ξ2 hE)
    (mul_le_mul_of_nonneg_left mean ξ2.le)

/-! ### Truncated offspring -/

lemma min_eq_sum (k L : ℕ) :
    ((min k L : ℕ) : ℝ≥0∞) = ∑ j ∈ Finset.range L, if j + 1 ≤ k then 1 else 0 := by
  rw [Finset.sum_boole]
  have : (Finset.range L).filter (fun j => j + 1 ≤ k) = Finset.range (min k L) := by
    ext j; simp; omega
  rw [this, Finset.card_range]

lemma truncated_sum (p : PMF ℕ) (L : ℕ) :
    (∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * p k)
      = ∑ j ∈ Finset.range L, p.toMeasure (Ici (j + 1)) := by
  simp only [min_eq_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PMF.toMeasure_apply _ measurableSet_Ici]
  refine tsum_congr fun k => ?_
  by_cases h : j + 1 ≤ k
  · simp [h]
  · simp [h]

lemma truncation {ν : OffspringLaw} {dt : ℝ} (hν : ValidOffspring ν dt) {a m : ℝ}
    (ha : 0 < a) (hm0 : 0 ≤ m) (hm : m < 1 + a * dt) :
    ∃ L : ℕ, ∀ b : ℝ, a ≤ b →
      ENNReal.ofReal m ≤ ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν b k := by
  have mean := (hν.1 a ha).2
  have lim : Tendsto (fun L : ℕ => ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν a k) atTop
      (𝓝 (∑' k : ℕ, (k : ℝ≥0∞) * ν a k)) := by
    have mono : Monotone (fun L : ℕ => ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν a k) := by
      intro L L' h
      refine ENNReal.tsum_le_tsum fun k => mul_le_mul_left ?_ _
      exact_mod_cast min_le_min_left k h
    have sup : (⨆ L : ℕ, ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν a k)
        = ∑' k : ℕ, (k : ℝ≥0∞) * ν a k := by
      refine le_antisymm (iSup_le fun L => ENNReal.tsum_le_tsum fun k =>
        mul_le_mul_left (by exact_mod_cast min_le_left k L) _) ?_
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      refine le_iSup_of_le (s.sup id) ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
        (ENNReal.sum_le_tsum s)
      have : k ≤ s.sup id := Finset.le_sup (f := id) hk
      rw [min_eq_left this]
    rw [← sup]
    exact tendsto_atTop_iSup mono
  rw [mean] at lim
  have lt : ENNReal.ofReal m < ENNReal.ofReal (1 + a * dt) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hm0 hm)).mpr hm
  obtain ⟨L, hL⟩ := (lim.eventually (lt_mem_nhds lt)).exists
  refine ⟨L, fun b hab => le_trans hL.le ?_⟩
  rw [truncated_sum, truncated_sum]
  exact Finset.sum_le_sum fun j _ => hν.2 a b ha hab (j + 1)

/-! ### One generation -/

/-- Truncated births produced by the first `A` individuals of a site. -/
def tbirths (k L : ℕ) (ω : Tape) (i : ℤ) (A : ℕ) : ℕ :=
  ∑ a ∈ Finset.range A, min (ω (k, i, a, false)).toNat L

/-- Arrivals at `j` among the first `b i` jumps of each site `i`. -/
def arrivals (k : ℕ) (ω : Tape) (S : Finset ℤ) (b : ℤ → ℕ) (j : ℤ) : ℕ :=
  ∑ i ∈ S, ∑ a ∈ Finset.range (b i), if ω (k, i, a, true) = j - i then 1 else 0

lemma arrivals_le_update {K k L : ℕ} {ω : Tape} {pop : Population} {S : Finset ℤ}
    {A b : ℤ → ℕ} (hA : ∀ i ∈ S, A i ≤ pop.count i)
    (hb : ∀ i ∈ S, b i ≤ tbirths k L ω i (A i)) (hK : ∀ i ∈ S, b i ≤ K) (j : ℤ) :
    arrivals k ω S b j ≤ (update K k ω pop).count j := by
  have enough : ∀ i ∈ S, b i ≤ births k ω pop i := by
    intro i hi
    refine le_trans (hb i hi) ?_
    rw [births_eq]
    unfold tbirths
    refine le_trans (Finset.sum_le_sum fun a _ => min_le_left _ _) ?_
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (hA i hi))
  have formula : (update K k ω pop).count j
      = ∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
          if a < births k ω pop i ∧ i + ω (k, i, a, true) = j then 1 else 0 := by
    have h := totalW_update (fun i => if i = j then 1 else 0) K k ω pop
    rw [← cnt_eq_totalW] at h
    unfold cnt at h
    have e : ((∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
          if a < births k ω pop i ∧ i + ω (k, i, a, true) = j then 1 else 0 : ℕ) : ℝ≥0∞)
        = ∑ i ∈ pop.toFinset, ∑ a ∈ Finset.range K,
          (if a < births k ω pop i then (1 : ℝ≥0∞) else 0)
            * (if i + ω (k, i, a, true) = j then 1 else 0) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases p : a < births k ω pop i <;> by_cases q : i + ω (k, i, a, true) = j
        <;> simp [p, q]
    rw [← e] at h
    exact_mod_cast h
  rw [formula]
  unfold arrivals
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ pop.toFinset)]
  have gone : (∑ i ∈ S.filter (fun i => i ∉ pop.toFinset),
      ∑ a ∈ Finset.range (b i), if ω (k, i, a, true) = j - i then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have c0 : pop.count i = 0 := List.count_eq_zero.mpr fun m => hi.2 (List.mem_toFinset.mpr m)
    have A0 : A i = 0 := Nat.le_zero.mp (c0 ▸ hA i hi.1)
    have b0 : b i = 0 := by
      have := hb i hi.1
      rw [A0] at this
      simpa [tbirths] using this
    simp [b0]
  rw [gone, add_zero]
  refine le_trans (Finset.sum_le_sum (g := fun i => ∑ a ∈ Finset.range K,
      if a < births k ω pop i ∧ i + ω (k, i, a, true) = j then 1 else 0) fun i hi => ?_)
    (Finset.sum_le_sum_of_subset fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.mem_filter] at hi
  refine le_trans (Finset.sum_le_sum (g := fun a =>
      if a < births k ω pop i ∧ i + ω (k, i, a, true) = j then 1 else 0) fun a ha => ?_)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (hK i hi.1)))
  have ab : a < births k ω pop i :=
    lt_of_lt_of_le (Finset.mem_range.mp ha) (enough i hi.1)
  by_cases q : ω (k, i, a, true) = j - i
  · have : i + ω (k, i, a, true) = j := by omega
    rw [if_pos q, if_pos ⟨ab, this⟩]
  · rw [if_neg q]; exact Nat.zero_le _

section OneStep

variable (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ)

lemma births_fail (k L : ℕ) (i : ℤ) (A : ℕ) (hA : 1 ≤ A) {m ξ : ℝ} (hm : 1 ≤ m)
    (hξ : 0 < ξ)
    (mean : ENNReal.ofReal m ≤ ∑' n : ℕ, ((min n L : ℕ) : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) :
    tapeLaw r ν ε dt dx {ω | (tbirths k L ω i A : ℝ) < (1 - ξ) * (m * A)}
      ≤ ENNReal.ofReal (L / (ξ ^ 2 * A)) := by
  set F : Finset Index := (Finset.range A).image (fun a => (k, i, a, false)) with hF
  set φ : Index → ℤ → ℝ := fun _ y => ((min y.toNat L : ℕ) : ℝ) with hφ
  have inj : Set.InjOn (fun a : ℕ => ((k, i, a, false) : Index)) (Finset.range A) := by
    intro a _ b _ h
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have sum : ∀ ω : Tape, (∑ c ∈ F, φ c (ω c)) = (tbirths k L ω i A : ℝ) := by
    intro ω
    rw [hF, Finset.sum_image inj]
    simp [tbirths, hφ]
  set p := ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) with hp
  have one : ∀ a : ℕ, m ≤ ∫ y, φ (k, i, a, false) y
      ∂factorLaw r ν ε dt dx (k, i, a, false) := by
    intro a
    have law_eq : factorLaw r ν ε dt dx (k, i, a, false)
        = (p.map (fun n : ℕ => (n : ℤ))).toMeasure := by
      simp [factorLaw, hp]
    have lint : (∫⁻ y, ENNReal.ofReal (φ (k, i, a, false) y)
          ∂factorLaw r ν ε dt dx (k, i, a, false))
        = ∑' n : ℕ, ((min n L : ℕ) : ℝ≥0∞) * p n := by
      rw [law_eq, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        lintegral_map (measurable_of_countable _) (measurable_of_countable _),
        lintegral_countable']
      refine tsum_congr fun n => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
      have e : ENNReal.ofReal (φ (k, i, a, false) (n : ℤ)) = ((min n L : ℕ) : ℝ≥0∞) := by
        simp only [hφ, Int.toNat_natCast, ENNReal.ofReal_natCast]
      rw [← e]
    haveI : IsProbabilityMeasure (factorLaw r ν ε dt dx (k, i, a, false)) := inferInstance
    have integ : Integrable (φ (k, i, a, false))
        (factorLaw r ν ε dt dx (k, i, a, false)) := by
      refine Integrable.mono' (integrable_const (L : ℝ))
        (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      simp only [hφ, Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast min_le_right _ _
    have eq := ofReal_integral_eq_lintegral_ofReal integ
      (Eventually.of_forall fun y => by simp [hφ])
    rw [lint] at eq
    have le := mean
    rw [← eq] at le
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun y => by simp [hφ])).mp le
  have means : m * A ≤ ∑ c ∈ F, ∫ y, φ c y ∂factorLaw r ν ε dt dx c := by
    rw [hF, Finset.sum_image inj]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => one a)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have Apos : (0 : ℝ) < A := by exact_mod_cast hA
  have mA : 0 < m * A := mul_pos (lt_of_lt_of_le one_pos hm) Apos
  have c := cheb (factorLaw r ν ε dt dx) F φ L (fun _ _ => by simp [hφ])
    (fun _ _ => by simp only [hφ]; exact_mod_cast min_le_right _ _) mA hξ means
  simp only [sum] at c
  refine le_trans c (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (pow_pos hξ 2) Apos) ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left Apos.le hm) (sq_nonneg _)

lemma arrivals_fail (k : ℕ) (S : Finset ℤ) (b : ℤ → ℕ) (j : ℤ) {E ξ : ℝ} (hE : 0 < E)
    (hξ : 0 < ξ) (mean : E ≤ ∑ i ∈ S, (b i : ℝ) * (mass dt dx (j - i)).toReal) :
    tapeLaw r ν ε dt dx {ω | (arrivals k ω S b j : ℝ) < (1 - ξ) * E}
      ≤ ENNReal.ofReal (1 / (ξ ^ 2 * E)) := by
  set F : Finset Index :=
    S.biUnion (fun i => (Finset.range (b i)).image (fun a => (k, i, a, true))) with hF
  set φ : Index → ℤ → ℝ := fun c y => if y = j - c.2.1 then 1 else 0 with hφ
  have disj : (S : Set ℤ).PairwiseDisjoint
      (fun i => (Finset.range (b i)).image (fun a => ((k, i, a, true) : Index))) := by
    intro i _ i' _ hne
    refine Finset.disjoint_left.mpr fun c hc hc' => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a', _, h⟩ := Finset.mem_image.mp hc'
    exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have inj : ∀ i : ℤ, Set.InjOn (fun a : ℕ => ((k, i, a, true) : Index))
      (Finset.range (b i)) := by
    intro i a _ a' _ h
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have split : ∀ g : Index → ℝ, (∑ c ∈ F, g c)
      = ∑ i ∈ S, ∑ a ∈ Finset.range (b i), g (k, i, a, true) := by
    intro g
    rw [hF, Finset.sum_biUnion disj]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_image (inj i)
  have sum : ∀ ω : Tape, (∑ c ∈ F, φ c (ω c)) = (arrivals k ω S b j : ℝ) := by
    intro ω
    rw [split (fun c => φ c (ω c))]
    unfold arrivals
    push_cast
    rfl
  have one : ∀ (i : ℤ) (a : ℕ), (∫ y, φ (k, i, a, true) y
      ∂factorLaw r ν ε dt dx (k, i, a, true)) = (mass dt dx (j - i)).toReal := by
    intro i a
    have law_eq : factorLaw r ν ε dt dx (k, i, a, true) = migrationLaw dt dx := by
      simp [factorLaw]
    have f : φ (k, i, a, true) = ({j - i} : Set ℤ).indicator (fun _ => (1 : ℝ)) := by
      funext y
      simp [hφ, Set.indicator_apply]
    rw [law_eq, f, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul,
      mul_one]
    rfl
  have means : E ≤ ∑ c ∈ F, ∫ y, φ c y ∂factorLaw r ν ε dt dx c := by
    rw [split (fun c => ∫ y, φ c y ∂factorLaw r ν ε dt dx c)]
    refine le_trans mean (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp only [one]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have c := cheb (factorLaw r ν ε dt dx) F φ 1
    (fun _ _ => by simp only [hφ]; split <;> norm_num)
    (fun _ _ => by simp only [hφ]; split <;> norm_num) hE hξ means
  simp only [sum] at c
  exact c

end OneStep

/-! ### Reaching a nearby site -/

lemma tsum_conv (d h : ℝ) (n : ℕ) : (∑' j, conv d h n j) = 1 := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
      simp only [conv]
      rw [ENNReal.tsum_comm]
      have : ∀ i, (∑' j, conv d h n i * mass d h (j - i)) = conv d h n i := by
        intro i
        rw [ENNReal.tsum_mul_left, tsum_shift (mass d h) i, tsum_mass, mul_one]
      simp only [this, ih]

/-- The rounded walk is at least as likely to be near `[a,b]` as the Gaussian walk. -/
lemma gauss_window {d h : ℝ} (hh : 0 < h) (hd : 0 < d) (n : ℕ) :
    ∀ a b : ℝ, gaussianReal 0 ((n : ℝ≥0) * d.toNNReal) (Icc a b)
      ≤ ∑' j : ℤ, if h * j ∈ Icc (a - n * h / 2) (b + n * h / 2)
          then conv d h n j else 0 := by
  induction n with
  | zero =>
      intro a b
      rw [Nat.cast_zero, zero_mul, gaussianReal_zero_var, Measure.dirac_apply' _ measurableSet_Icc]
      refine le_trans ?_ (ENNReal.le_tsum 0)
      by_cases m : (0 : ℝ) ∈ Icc a b
      · simp [m, conv, Set.indicator_of_mem]
      · simp [Set.indicator_of_notMem m]
  | succ n ih =>
      intro a b
      have split : gaussianReal 0 (((n + 1 : ℕ) : ℝ≥0) * d.toNNReal)
          = (gaussianReal 0 ((n : ℝ≥0) * d.toNNReal)).conv (gaussianReal 0 d.toNNReal) := by
        rw [gaussianReal_conv_gaussianReal, add_zero]
        congr 1; push_cast; ring
      rw [split, ← lintegral_indicator_one measurableSet_Icc, Measure.lintegral_conv
        (measurable_one.indicator measurableSet_Icc), lintegral_lintegral_swap]
      swap
      · exact ((measurable_one.indicator measurableSet_Icc).comp
          (measurable_fst.add measurable_snd)).aemeasurable
      set W : ℤ → ℝ≥0∞ := fun j =>
        if h * j ∈ Icc (a - (n + 1 : ℕ) * h / 2) (b + (n + 1 : ℕ) * h / 2) then 1 else 0
        with hW
      have inner : ∀ y : ℝ,
          (∫⁻ x, (Icc a b).indicator 1 (x + y) ∂gaussianReal 0 ((n : ℝ≥0) * d.toNNReal))
            ≤ ∑' i : ℤ, conv d h n i * W (i + gaussianJumpIndex h y) := by
        intro y
        have e : (fun x : ℝ => (Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y))
            = (Icc (a - y) (b - y)).indicator 1 := by
          funext x
          simp only [Set.indicator_apply, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le,
            Pi.one_apply]
        rw [e, lintegral_indicator_one measurableSet_Icc]
        refine le_trans (ih _ _) (ENNReal.tsum_le_tsum fun i => ?_)
        split
        · rename_i m
          have er := abs_le.mp (err_abs_le hh y)
          have : h * ((i + gaussianJumpIndex h y : ℤ) : ℝ) = h * i + (y + err h y) := by
            unfold err snap; push_cast; ring
          have inW : h * ((i + gaussianJumpIndex h y : ℤ) : ℝ)
              ∈ Icc (a - (n + 1 : ℕ) * h / 2) (b + (n + 1 : ℕ) * h / 2) := by
            rw [this]
            push_cast
            constructor <;> linarith [m.1, m.2, er.1, er.2]
          simp only [hW, if_pos inW, mul_one, le_refl]
        · exact zero_le
      refine le_trans (lintegral_mono inner) ?_
      have meas : ∀ i : ℤ, Measurable (fun y => conv d h n i * W (i + gaussianJumpIndex h y)) :=
        fun i => (measurable_of_countable (fun k : ℤ => conv d h n i * W (i + k))).comp
          (jumpIndex_measurable h)
      rw [lintegral_tsum (fun i => (meas i).aemeasurable)]
      have each : ∀ i : ℤ, (∫⁻ y, conv d h n i * W (i + gaussianJumpIndex h y)
            ∂gaussianReal 0 d.toNNReal)
          = ∑' k : ℤ, conv d h n i * (W (i + k) * mass d h k) := by
        intro i
        have : (∫⁻ y, conv d h n i * W (i + gaussianJumpIndex h y) ∂gaussianReal 0 d.toNNReal)
            = ∫⁻ k, conv d h n i * W (i + k) ∂migrationLaw d h := by
          unfold migrationLaw
          rw [lintegral_map (measurable_of_countable _) (jumpIndex_measurable h)]
        rw [this, lintegral_migration]
        exact tsum_congr fun k => by ring
      simp only [each]
      refine le_of_eq ?_
      have target : ∀ j : ℤ, (if h * j ∈ Icc (a - (n + 1 : ℕ) * h / 2)
            (b + (n + 1 : ℕ) * h / 2) then conv d h (n + 1) j else 0)
          = ∑' i : ℤ, conv d h n i * (W j * mass d h (j - i)) := by
        intro j
        simp only [hW]
        split
        · simp [conv]
        · simp
      simp only [target]
      rw [ENNReal.tsum_comm (f := fun j i => conv d h n i * (W j * mass d h (j - i)))]
      refine tsum_congr fun i => ?_
      rw [← tsum_shift_add (fun j => conv d h n i * (W j * mass d h (j - i))) i]
      exact tsum_congr fun k => by rw [add_sub_cancel_left]

/-- Mass of jumps longer than `w` sites. -/
def longMass (d h : ℝ) (w : ℕ) : ℝ≥0∞ :=
  ∑' k : ℤ, if (w : ℤ) < |k| then mass d h k else 0

lemma longMass_small (d h : ℝ) {e : ℝ≥0∞} (he : 0 < e) (w0 : ℕ) :
    ∃ w : ℕ, w0 ≤ w ∧ longMass d h w ≤ e := by
  have fin : (∑' k, mass d h k) ≠ ∞ := by rw [tsum_mass]; exact ENNReal.one_ne_top
  have lim := ENNReal.tendsto_tsum_compl_atTop_zero fin
  obtain ⟨s, hs⟩ := ((lim.eventually (gt_mem_nhds he)).exists)
  set w := max w0 (s.sup fun k => k.natAbs) with hw
  refine ⟨w, le_max_left _ _, le_trans ?_ hs.le⟩
  unfold longMass
  have sub : ∀ k : ℤ, (w : ℤ) < |k| → k ∉ s := by
    intro k hk mem
    have a : k.natAbs ≤ s.sup fun k => k.natAbs := Finset.le_sup (f := fun k => k.natAbs) mem
    have b : k.natAbs ≤ w := le_trans a (le_max_right _ _)
    rw [Int.abs_eq_natAbs] at hk
    have : (k.natAbs : ℤ) ≤ w := by exact_mod_cast b
    omega
  rw [show (∑' b : {x // x ∉ s}, mass d h b)
      = ∑' k, Set.indicator {a : ℤ | a ∉ s} (mass d h) k from
        tsum_subtype {a : ℤ | a ∉ s} (mass d h)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  split
  · rename_i hk
    rw [Set.indicator_of_mem (show k ∈ {a : ℤ | a ∉ s} from sub k hk)]
  · exact zero_le

/-- Probability of travelling to `j` in `n` jumps of length at most `w`. -/
def tconv (d h : ℝ) (w : ℕ) : ℕ → ℤ → ℝ
  | 0 => fun j => if j = 0 then 1 else 0
  | n + 1 => fun j => ∑ i ∈ Finset.Icc (-((n * w : ℕ) : ℤ)) (n * w : ℕ),
      tconv d h w n i * (if |j - i| ≤ (w : ℤ) then (mass d h (j - i)).toReal else 0)

lemma tconv_nonneg (d h : ℝ) (w n : ℕ) (j : ℤ) : 0 ≤ tconv d h w n j := by
  induction n generalizing j with
  | zero => simp only [tconv]; split <;> norm_num
  | succ n ih =>
      simp only [tconv]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (ih i) ?_
      split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl

lemma tconv_support (d h : ℝ) (w n : ℕ) (j : ℤ) (hj : tconv d h w n j ≠ 0) :
    |j| ≤ ((n * w : ℕ) : ℤ) := by
  induction n generalizing j with
  | zero =>
      simp only [tconv] at hj
      split at hj
      · rename_i k; simp [k]
      · exact absurd rfl hj
  | succ n ih =>
      simp only [tconv] at hj
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      have a := ih i (left_ne_zero_of_mul hne)
      have b : |j - i| ≤ (w : ℤ) := by
        by_contra c
        exact right_ne_zero_of_mul hne (if_neg c)
      have := abs_add_le i (j - i)
      rw [add_sub_cancel] at this
      push_cast at a ⊢
      have e : ((n : ℤ) + 1) * w = n * w + w := by ring
      omega

lemma mass_pos {d h : ℝ} (hh : 0 < h) (hd : 0 < d) (k : ℤ) : 0 < (mass d h k).toReal := by
  have v : d.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero, not_le] using hd
  refine ENNReal.toReal_pos ?_ ?_
  swap
  · unfold mass migrationLaw
    haveI : IsProbabilityMeasure ((gaussianReal 0 d.toNNReal).map (gaussianJumpIndex h)) :=
      Measure.isProbabilityMeasure_map (jumpIndex_measurable h).aemeasurable
    exact measure_ne_top _ _
  intro zero
  unfold mass migrationLaw at zero
  rw [Measure.map_apply (jumpIndex_measurable h) (measurableSet_singleton k)] at zero
  have sub : Ico (h * k - h / 2) (h * k + h / 2) ⊆ gaussianJumpIndex h ⁻¹' {k} := by
    intro z hz
    show gaussianJumpIndex h z = k
    unfold gaussianJumpIndex
    rw [Int.floor_eq_iff]
    have a : (k : ℝ) - 1 / 2 ≤ z / h := by rw [le_div_iff₀ hh]; nlinarith [hz.1]
    have b : z / h < (k : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hh]; nlinarith [hz.2]
    constructor <;> linarith
  have null := measure_mono_null sub zero
  have vol := gaussianReal_absolutelyContinuous' 0 v null
  rw [Real.volume_Ico] at vol
  have : (0 : ℝ) < h * k + h / 2 - (h * k - h / 2) := by linarith
  exact absurd vol (ne_of_gt (ENNReal.ofReal_pos.mpr this))

lemma tconv_pos {d h : ℝ} (hh : 0 < h) (hd : 0 < d) (w n : ℕ) (j : ℤ)
    (hj : |j| ≤ ((n * w : ℕ) : ℤ)) : 0 < tconv d h w n j := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by simpa using hj
      simp [tconv, this]
  | succ n ih =>
      set i : ℤ := max (-((n * w : ℕ) : ℤ)) (min j ((n * w : ℕ) : ℤ)) with hi
      have e : (((n + 1) * w : ℕ) : ℤ) = ((n * w : ℕ) : ℤ) + w := by push_cast; ring
      rw [e] at hj
      have bounds := abs_le.mp hj
      have nw : (0 : ℤ) ≤ ((n * w : ℕ) : ℤ) := Int.natCast_nonneg _
      have ii : |i| ≤ ((n * w : ℕ) : ℤ) := by
        rw [abs_le]; omega
      have step : |j - i| ≤ (w : ℤ) := by
        rw [abs_le]; omega
      simp only [tconv]
      refine Finset.sum_pos' (fun l _ => mul_nonneg (tconv_nonneg _ _ _ _ _) ?_)
        ⟨i, Finset.mem_Icc.mpr (abs_le.mp ii), mul_pos (ih i ii) ?_⟩
      · split
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      · rw [if_pos step]; exact mass_pos hh hd _

lemma conv_le_tconv {d h : ℝ} (w n : ℕ) :
    ∃ H : ℤ → ℝ≥0∞, (∀ j, conv d h n j ≤ ENNReal.ofReal (tconv d h w n j) + H j) ∧
      (∑' j, H j) ≤ n * longMass d h w := by
  induction n with
  | zero =>
      refine ⟨fun _ => 0, fun j => ?_, by simp⟩
      simp only [conv, tconv, add_zero]
      split <;> simp
  | succ n ih =>
      obtain ⟨H, hle, hm⟩ := ih
      have fin : ∀ j, mass d h j ≠ ∞ := by
        intro j
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← tsum_mass d h]; exact ENNReal.le_tsum j
      -- the truncated mass never exceeds the full one
      have under : ∀ m, ∀ j, ENNReal.ofReal (tconv d h w m j) ≤ conv d h m j := by
        intro m
        induction m with
        | zero => intro j; simp only [conv, tconv]; split <;> simp
        | succ m ihm =>
            intro j
            simp only [conv, tconv]
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (tconv_nonneg _ _ _ _ _)
              (by split <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))]
            refine le_trans (Finset.sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum _)
            rw [ENNReal.ofReal_mul (tconv_nonneg _ _ _ _ _)]
            refine mul_le_mul' (ihm i) ?_
            split
            · rw [ENNReal.ofReal_toReal (fin _)]
            · simp
      set Q : ℤ → ℝ≥0∞ := fun j => ∑' i, ENNReal.ofReal (tconv d h w n i)
        * (if (w : ℤ) < |j - i| then mass d h (j - i) else 0) with hQ
      set R : ℤ → ℝ≥0∞ := fun j => ∑' i, H i * mass d h (j - i) with hR
      refine ⟨fun j => Q j + R j, fun j => ?_, ?_⟩
      · have full : ENNReal.ofReal (tconv d h w (n + 1) j)
            = ∑' i, ENNReal.ofReal (tconv d h w n i)
              * (if |j - i| ≤ (w : ℤ) then mass d h (j - i) else 0) := by
          rw [tsum_eq_sum (s := Finset.Icc (-((n * w : ℕ) : ℤ)) (n * w : ℕ))]
          · simp only [tconv]
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (tconv_nonneg _ _ _ _ _)
              (by split <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ENNReal.ofReal_mul (tconv_nonneg _ _ _ _ _)]
            congr 1
            split
            · rw [ENNReal.ofReal_toReal (fin _)]
            · simp
          · intro i hi
            have : tconv d h w n i = 0 := by
              by_contra c
              exact hi (Finset.mem_Icc.mpr (abs_le.mp (tconv_support d h w n i c)))
            simp [this]
        rw [full]
        simp only [conv, hQ, hR]
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun i => ?_
        refine le_trans (mul_le_mul_left (hle i) _) (le_of_eq ?_)
        rw [add_mul, ← add_assoc, ← mul_add]
        congr 2
        by_cases c : |j - i| ≤ (w : ℤ)
        · rw [if_pos c, if_neg (not_lt.mpr c), add_zero]
        · rw [if_neg c, if_pos (not_le.mp c), zero_add]
      · rw [ENNReal.tsum_add]
        have q : (∑' j, Q j) ≤ longMass d h w := by
          simp only [hQ]
          rw [ENNReal.tsum_comm]
          have : ∀ i, (∑' j, ENNReal.ofReal (tconv d h w n i)
                * (if (w : ℤ) < |j - i| then mass d h (j - i) else 0))
              = ENNReal.ofReal (tconv d h w n i) * longMass d h w := by
            intro i
            rw [ENNReal.tsum_mul_left]
            congr 1
            exact tsum_shift (fun k : ℤ => if (w : ℤ) < |k| then mass d h k else 0) i
          simp only [this]
          rw [ENNReal.tsum_mul_right]
          have : (∑' i, ENNReal.ofReal (tconv d h w n i)) ≤ 1 := by
            rw [← tsum_conv d h n]
            exact ENNReal.tsum_le_tsum (under n)
          exact le_trans (mul_le_mul_left this _) (le_of_eq (one_mul _))
        have rr : (∑' j, R j) = ∑' i, H i := by
          simp only [hR]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun i => ?_
          rw [ENNReal.tsum_mul_left, tsum_shift (mass d h) i, tsum_mass, mul_one]
        rw [rr]
        refine le_trans (add_le_add q hm) (le_of_eq ?_)
        push_cast; ring

/-- The Gaussian lower bound for a window of width `m h` around `D`. -/
def glow (d h : ℝ) (m : ℕ) (D : ℝ) : ℝ :=
  m * h / Real.sqrt (2 * Real.pi * (m * d)) * Real.exp (-(D + m * h / 2) ^ 2 / (2 * (m * d)))

lemma glow_pos {d h : ℝ} (hh : 0 < h) (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) (D : ℝ) :
    0 < glow d h m D := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold glow
  have : 0 < Real.sqrt (2 * Real.pi * (m * d)) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Some site near `D` is reached with probability at least the Gaussian bound
divided by the number of candidates. -/
lemma reach_site {d h : ℝ} (hh : 0 < h) (hd : 0 < d) {m w : ℕ} (hm : 1 ≤ m) {D Dmax : ℝ}
    (hD : |D| ≤ Dmax)
    (hw : (m : ℝ≥0∞) * longMass d h w ≤ ENNReal.ofReal (glow d h m Dmax / 2)) :
    ∃ z : ℤ, |h * z - D| ≤ m * h ∧
      glow d h m |D| / (2 * (2 * m + 1)) ≤ tconv d h w m z := by
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have md : 0 < (m : ℝ) * d := mul_pos mr hd
  set J : Finset ℤ := Finset.Icc ⌈(D - m * h) / h⌉ ⌊(D + m * h) / h⌋ with hJ
  have memJ : ∀ z : ℤ, z ∈ J ↔ |h * z - D| ≤ m * h := by
    intro z
    rw [hJ, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh,
      abs_le]
    constructor
    · rintro ⟨a, b⟩; constructor <;> linarith
    · rintro ⟨a, b⟩; constructor <;> linarith
  have cardJ : J.card ≤ 2 * m + 1 := by
    rw [hJ, Int.card_Icc]
    have a := Int.le_ceil ((D - m * h) / h)
    have b := Int.floor_le ((D + m * h) / h)
    have e : (D + m * h) / h = (D - m * h) / h + 2 * m := by field_simp; ring
    have : (⌊(D + m * h) / h⌋ : ℝ) - ⌈(D - m * h) / h⌉ ≤ 2 * m := by linarith
    have : ⌊(D + m * h) / h⌋ - ⌈(D - m * h) / h⌉ ≤ 2 * (m : ℤ) := by exact_mod_cast this
    omega
  have gauss : ENNReal.ofReal (glow d h m |D|)
      ≤ gaussianReal 0 ((m : ℝ≥0) * d.toNNReal) (Icc (D - m * h / 2) (D + m * h / 2)) := by
    have v : (m : ℝ≥0) * d.toNNReal ≠ 0 := by
      refine mul_ne_zero ?_ (by simpa [Real.toNNReal_eq_zero, not_le] using hd)
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
    rw [gaussianReal_apply 0 v]
    set low := (Real.sqrt (2 * Real.pi * (m * d)))⁻¹
      * Real.exp (-(|D| + m * h / 2) ^ 2 / (2 * (m * d))) with hlow
    have pt : ∀ y ∈ Icc (D - m * h / 2) (D + m * h / 2),
        ENNReal.ofReal low ≤ gaussianPDF 0 ((m : ℝ≥0) * d.toNNReal) y := by
      intro y hy
      unfold gaussianPDF gaussianPDFReal
      refine ENNReal.ofReal_le_ofReal ?_
      have cast : (((m : ℝ≥0) * d.toNNReal : ℝ≥0) : ℝ) = m * d := by
        push_cast
        rw [Real.coe_toNNReal _ hd.le]
      rw [cast, sub_zero, hlow]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      have : |y| ≤ |D| + m * h / 2 := by
        have a := abs_add_le (y - D) D
        rw [sub_add_cancel] at a
        have b : |y - D| ≤ m * h / 2 := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        linarith
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine le_trans ?_ (setLIntegral_mono (measurable_gaussianPDF _ _) pt)
    rw [setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by rw [hlow]; positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold glow
    rw [hlow]; ring
  have window := gauss_window hh hd m (D - m * h / 2) (D + m * h / 2)
  have asum : (∑' j : ℤ, if h * j ∈ Icc (D - m * h / 2 - m * h / 2)
        (D + m * h / 2 + m * h / 2) then conv d h m j else 0)
      = ∑ j ∈ J, conv d h m j := by
    have iff : ∀ j : ℤ, h * j ∈ Icc (D - m * h / 2 - m * h / 2)
        (D + m * h / 2 + m * h / 2) ↔ j ∈ J := by
      intro j
      rw [memJ, abs_le, mem_Icc]
      constructor
      · rintro ⟨a, b⟩; constructor <;> linarith
      · rintro ⟨a, b⟩; constructor <;> linarith
    rw [tsum_eq_sum (s := J)]
    · exact Finset.sum_congr rfl fun j hj => if_pos ((iff j).mpr hj)
    · intro j hj; exact if_neg fun c => hj ((iff j).mp c)
  rw [asum] at window
  obtain ⟨H, hle, hH⟩ := conv_le_tconv (d := d) (h := h) w m
  have anti : glow d h m Dmax ≤ glow d h m |D| := by
    unfold glow
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    refine pow_le_pow_left₀ ?_ (by linarith) 2
    have : 0 ≤ (m : ℝ) * h / 2 := by positivity
    linarith [abs_nonneg D]
  have gD := glow_pos hh hd hm |D|
  have half : ENNReal.ofReal (glow d h m |D| / 2) ≤ ∑ j ∈ J, ENNReal.ofReal (tconv d h w m j) := by
    have a : ENNReal.ofReal (glow d h m |D|)
        ≤ (∑ j ∈ J, ENNReal.ofReal (tconv d h w m j))
          + ENNReal.ofReal (glow d h m |D| / 2) := by
      refine le_trans gauss (le_trans window ?_)
      refine le_trans (Finset.sum_le_sum fun j _ => hle j) ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      refine le_trans (ENNReal.sum_le_tsum _) (le_trans hH (le_trans hw ?_))
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have e : ENNReal.ofReal (glow d h m |D|)
        = ENNReal.ofReal (glow d h m |D| / 2) + ENNReal.ofReal (glow d h m |D| / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    rw [e] at a
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp a
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => tconv_nonneg _ _ _ _ _)] at half
  have real := (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun j _ => tconv_nonneg d h w m j)).mp half
  have Jne : J.Nonempty := by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    rw [c, Finset.sum_empty] at real
    linarith
  obtain ⟨z, hz, hmax⟩ := J.exists_max_image (tconv d h w m) Jne
  refine ⟨z, (memJ z).mp hz, ?_⟩
  have bound : (∑ j ∈ J, tconv d h w m j) ≤ (2 * m + 1) * tconv d h w m z := by
    refine le_trans (Finset.sum_le_card_nsmul J _ _ hmax) ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (tconv_nonneg _ _ _ _ _)
    exact_mod_cast cardJ
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end

end Lip2105

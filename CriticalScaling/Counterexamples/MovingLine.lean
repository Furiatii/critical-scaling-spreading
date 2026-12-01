import CriticalScaling.Model.Statement
import CriticalScaling.Model.Helpers

/-! Refutation of the literal Borel formulation `OMA.S_arxiv_2105_06985.main`.

The growth rate is 2 on the line y = 3s and 1 elsewhere. The meshes have an irrational
ratio dx / dt, so the particle system only meets the line at the first generation. -/

namespace Refute2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### The growth rate is good -/

def rate : Growth := fun s y => if y = 3 * s then 2 else 1

lemma rate_measurable : Measurable (Function.uncurry rate) := by
  unfold Function.uncurry rate
  exact Measurable.ite
    (measurableSet_eq_fun measurable_snd (measurable_fst.const_mul 3))
    measurable_const measurable_const

lemma rate_le_two (s y : ℝ) : rate s y ≤ 2 := by
  unfold rate; split <;> norm_num

lemma one_le_rate (s y : ℝ) : 1 ≤ rate s y := by
  unfold rate; split <;> norm_num

def cut (d s : ℝ) : ℝ := Real.smoothTransition (2 - s / d)

def bump (d w : ℝ) : ℝ := Real.smoothTransition (1 - (2 * w / d) ^ 2)

def upper (d : ℝ) : Growth := fun s y => 2 - (1 - cut d s) * (1 - bump d (y - 3 * s))

def traj (d s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, Real.sqrt (2 * (1 + cut d u))

lemma cut_nonneg (d s : ℝ) : 0 ≤ cut d s := Real.smoothTransition.nonneg _

lemma cut_le_one (d s : ℝ) : cut d s ≤ 1 := Real.smoothTransition.le_one _

lemma cut_contDiff (d : ℝ) : ContDiff ℝ 1 (cut d) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const d))

lemma bump_contDiff (d : ℝ) : ContDiff ℝ 1 (bump d) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_const.mul contDiff_id).div_const d).pow 2))

lemma cut_eq_one {d s : ℝ} (hd : 0 < d) (h : s ≤ d) : cut d s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : s / d ≤ 1 := (div_le_one hd).mpr h
  linarith

lemma cut_eq_zero {d s : ℝ} (hd : 0 < d) (h : 2 * d ≤ s) : cut d s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ s / d := (le_div_iff₀ hd).mpr h
  linarith

lemma bump_zero (d : ℝ) : bump d 0 = 1 := by
  apply Real.smoothTransition.one_of_one_le
  simp

lemma bump_eq_zero {d w : ℝ} (hd : 0 < d) (h : d / 2 ≤ |w|) : bump d w = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 1 ≤ |2 * w / d| := by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_two, le_div_iff₀ hd]
    linarith
  have h2 : 1 ≤ (2 * w / d) ^ 2 := by
    rw [← sq_abs]; nlinarith
  linarith

/-- A C¹ function whose derivative vanishes off a segment has a bounded derivative. -/
lemma bounded_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (h : ∀ x, x ∉ Icc a b → deriv f x = 0) : ∃ C, 0 ≤ C ∧ ∀ x, |deriv f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)
  · simp [h x hx]

lemma cut_deriv_bound {d : ℝ} (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ x, |deriv (cut d) x| ≤ C := by
  apply bounded_deriv (cut_contDiff d) (a := d) (b := 2 * d)
  intro x hx
  rcases lt_or_ge x d with h | h
  · have : cut d =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with y hy using cut_eq_one hd (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have h' : 2 * d < x := by
      by_contra hc
      exact hx ⟨h, not_lt.mp hc⟩
    have : cut d =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h'] with y hy using cut_eq_zero hd (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma bump_deriv_bound {d : ℝ} (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ x, |deriv (bump d) x| ≤ C := by
  apply bounded_deriv (bump_contDiff d) (a := -d) (b := d)
  intro x hx
  have h : d < |x| := by
    by_contra hc
    exact hx (abs_le.mp (not_lt.mp hc))
  have : bump d =ᶠ[𝓝 x] fun _ => 0 := by
    have ho : IsOpen {y : ℝ | d < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds h] with y hy
    exact bump_eq_zero hd (by have : d < |y| := hy; linarith)
  rw [this.deriv_eq]; simp

lemma upper_smooth {d : ℝ} (hd : 0 < d) : SmoothGrowth (upper d) := by
  constructor
  · apply ContDiff.contDiffOn
    unfold Function.uncurry upper
    exact contDiff_const.sub
      ((contDiff_const.sub ((cut_contDiff d).comp contDiff_fst)).mul
        (contDiff_const.sub ((bump_contDiff d).comp
          (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))))
  obtain ⟨A, hA0, hA⟩ := cut_deriv_bound hd
  obtain ⟨B, hB0, hB⟩ := bump_deriv_bound hd
  refine ⟨A + 3 * B, B, fun s _ y => ?_⟩
  have hcut : ∀ u, HasDerivAt (cut d) (deriv (cut d) u) u := fun u =>
    ((cut_contDiff d).differentiable one_ne_zero u).hasDerivAt
  have hbump : ∀ u, HasDerivAt (bump d) (deriv (bump d) u) u := fun u =>
    ((bump_contDiff d).differentiable one_ne_zero u).hasDerivAt
  have hb0 : ∀ w, 0 ≤ bump d w := fun w => Real.smoothTransition.nonneg _
  have hb1 : ∀ w, bump d w ≤ 1 := fun w => Real.smoothTransition.le_one _
  have e1 : |1 - cut d s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [cut_nonneg d s, cut_le_one d s]
  have e2 : |1 - bump d (y - 3 * s)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hb0 (y - 3 * s), hb1 (y - 3 * s)]
  constructor
  · have inner : HasDerivAt (fun u : ℝ => y - 3 * u) (-3) s := by
      simpa using ((hasDerivAt_id s).const_mul 3).const_sub y
    have total : HasDerivAt (fun u => upper d u y)
        (-((-(deriv (cut d) s)) * (1 - bump d (y - 3 * s))
          + (1 - cut d s) * (-(deriv (bump d) (y - 3 * s) * (-3))))) s := by
      unfold upper
      exact (((hcut s).const_sub 1).mul
        (((hbump (y - 3 * s)).comp s inner).const_sub 1)).const_sub 2
    rw [total.deriv, abs_neg]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      calc _ ≤ A * 1 := mul_le_mul (hA s) e2 (abs_nonneg _) hA0
        _ = A := mul_one A
    · have hn : |-(deriv (bump d) (y - 3 * s) * (-3))| ≤ 3 * B := by
        rw [abs_neg, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact mul_le_mul_of_nonneg_left (hB _) (by norm_num)
      rw [abs_mul]
      calc _ ≤ 1 * (3 * B) := mul_le_mul e1 hn (abs_nonneg _) zero_le_one
        _ = 3 * B := one_mul _
  · have inner : HasDerivAt (fun v : ℝ => v - 3 * s) 1 y := (hasDerivAt_id y).sub_const _
    have total : HasDerivAt (upper d s)
        (-((1 - cut d s) * (-(deriv (bump d) (y - 3 * s) * 1)))) y := by
      have h := ((((hbump (y - 3 * s)).comp y inner).const_sub 1).const_mul
        (1 - cut d s)).const_sub 2
      exact h
    rw [total.deriv, abs_neg, abs_mul, abs_neg, mul_one]
    calc _ ≤ 1 * B := mul_le_mul e1 (hB _) (abs_nonneg _) zero_le_one
      _ = B := one_mul _

lemma speed_continuous (d : ℝ) : Continuous fun u => Real.sqrt (2 * (1 + cut d u)) :=
  Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (cut_contDiff d).continuous))

lemma speed_le_two (d u : ℝ) : Real.sqrt (2 * (1 + cut d u)) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [cut_le_one d u]

lemma sqrt_two_le_speed (d u : ℝ) : Real.sqrt 2 ≤ Real.sqrt (2 * (1 + cut d u)) :=
  Real.sqrt_le_sqrt (by linarith [cut_nonneg d u])

lemma traj_le {d s : ℝ} (hs : 0 ≤ s) : traj d s ≤ 2 * s := by
  have h : traj d s ≤ ∫ _ in (0 : ℝ)..s, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hs ((speed_continuous d).intervalIntegrable _ _)
      intervalIntegrable_const (fun u _ => speed_le_two d u)
  simpa [mul_comm] using h

lemma upper_along {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    upper d s (traj d s) = 1 + cut d s := by
  unfold upper
  rcases le_or_gt s d with h | h
  · rw [cut_eq_one hd h]; ring
  · have hz : bump d (traj d s - 3 * s) = 0 := by
      apply bump_eq_zero hd
      have := traj_le (d := d) hs
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [hz]; ring

lemma upper_trajectory {d : ℝ} (hd : 0 < d) : CauchyTrajectory (upper d) 0 (traj d) := by
  have der : ∀ s, HasDerivAt (traj d) (Real.sqrt (2 * (1 + cut d s))) s := fun s =>
    ((speed_continuous d).integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨by simp [traj], ?_, fun s hs => ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun s => (der s).continuousAt).continuousOn
  · rw [upper_along hd (le_of_lt hs)]
    exact der s

lemma traj_close {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    |Real.sqrt 2 * s - traj d s| ≤ 4 * d := by
  set g : ℝ → ℝ := fun u => Real.sqrt (2 * (1 + cut d u)) - Real.sqrt 2 with hg
  have gc : Continuous g := (speed_continuous d).sub continuous_const
  have g0 : ∀ u, 0 ≤ g u := fun u => sub_nonneg.mpr (sqrt_two_le_speed d u)
  have g2 : ∀ u, g u ≤ 2 := fun u => by
    have := speed_le_two d u
    have := Real.sqrt_nonneg 2
    simp only [hg]; linarith
  have eq : traj d s - Real.sqrt 2 * s = ∫ u in (0 : ℝ)..s, g u := by
    rw [hg, intervalIntegral.integral_sub ((speed_continuous d).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp [traj, mul_comm]
  have nonneg : 0 ≤ ∫ u in (0 : ℝ)..s, g u :=
    intervalIntegral.integral_nonneg hs (fun u _ => g0 u)
  have small : ∀ b, 0 ≤ b → b ≤ 2 * d → (∫ u in (0 : ℝ)..b, g u) ≤ 4 * d := by
    intro b hb hbd
    have h : (∫ u in (0 : ℝ)..b, g u) ≤ ∫ _ in (0 : ℝ)..b, (2 : ℝ) :=
      intervalIntegral.integral_mono_on hb (gc.intervalIntegrable _ _)
        intervalIntegrable_const (fun u _ => g2 u)
    simp at h; linarith
  have bound : (∫ u in (0 : ℝ)..s, g u) ≤ 4 * d := by
    rcases le_or_gt s (2 * d) with h | h
    · exact small s hs h
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (gc.intervalIntegrable 0 (2 * d)) (gc.intervalIntegrable (2 * d) s)]
      have tail : (∫ u in (2 * d)..s, g u) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro u hu
          rw [uIcc_of_le (le_of_lt h)] at hu
          simp [hg, cut_eq_zero hd hu.1]
      rw [tail, add_zero]
      exact small _ (by linarith) le_rfl
  rw [abs_sub_comm, eq, abs_of_nonneg nonneg]
  exact bound

lemma rate_good : GoodGrowthAt rate 0 := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine ⟨1, 2, fun _ _ _ => 1, fun n => upper (1 / ((n : ℝ) + 1)),
    fun _ s => Real.sqrt 2 * s, fun n => traj (1 / ((n : ℝ) + 1)),
    one_pos, one_lt_two, fun n => ?_, fun T _ η hη => ?_⟩
  · refine ⟨?_, upper_smooth (pos n), ?_, upper_trajectory (pos n), ?_⟩
    · refine ⟨contDiffOn_const, 0, 0, fun s _ y => ?_⟩
      simp
    · refine ⟨by simp, (continuous_const.mul continuous_id).continuousOn, fun s _ => ?_⟩
      simpa using (hasDerivAt_id s).const_mul (Real.sqrt 2)
    · intro s _ y
      have c0 := cut_nonneg (1 / ((n : ℝ) + 1)) s
      have c1 := cut_le_one (1 / ((n : ℝ) + 1)) s
      have b0 : 0 ≤ bump (1 / ((n : ℝ) + 1)) (y - 3 * s) := Real.smoothTransition.nonneg _
      have b1 : bump (1 / ((n : ℝ) + 1)) (y - 3 * s) ≤ 1 := Real.smoothTransition.le_one _
      refine ⟨le_rfl, one_le_rate s y, ?_, ?_⟩
      · unfold rate upper
        split
        · rename_i h
          dsimp only
          have : y - 3 * s = 0 := by linarith
          rw [this, bump_zero]; linarith
        · dsimp only; nlinarith
      · unfold upper; dsimp only; nlinarith
  · have lim : Tendsto (fun n : ℕ => 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (4 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4
    rw [mul_zero] at lim
    filter_upwards [lim.eventually (gt_mem_nhds hη)] with n hn
    intro s hs
    exact lt_of_le_of_lt (traj_close (pos n) hs.1) hn

/-! ### The variational value is below the cutoff -/

def line : Path where
  pos s := 3 - 3 * s
  velocity _ := -3
  locallySquareIntegrable _ _ := memLp_const _
  primitive s _ := by
    simp; ring

lemma line_action (a b : ℝ) : action rate 1 line a b = (b - a) * (5 / 2) := by
  unfold action
  have h : (fun s => (line.velocity s) ^ 2 / 2 - rate (1 - s) (line.pos s))
      = fun _ => (5 / 2 : ℝ) := by
    funext s
    have e : (3 : ℝ) - 3 * s = 3 * (1 - s) := by ring
    simp [line, rate, e]
    norm_num
  rw [h]; simp; ring

lemma value_lt : cutoffValue rate 3 1 3 < (3 : EReal) := by
  have le : cutoffValue rate 3 1 3 ≤ ((5 / 2 : ℝ) : EReal) := by
    unfold cutoffValue
    apply sSup_le
    rintro w ⟨⟨τ, hτ⟩, rfl⟩
    have hb := hτ.1 line
    refine le_trans (sInf_le (show (action rate 1 line 0 (τ line) : EReal) ∈ _ from ?_)) ?_
    · refine ⟨line, by simp [line], by simp [line], fun a ha => ?_, rfl⟩
      rw [line_action]
      have h1 := ha.1
      show (τ line - a) * (5 / 2) < 3
      nlinarith [hb.2]
    · rw [line_action]
      exact EReal.coe_le_coe_iff.mpr (by nlinarith [hb.2])
  refine lt_of_le_of_lt le ?_
  show ((5 / 2 : ℝ) : EReal) < ((3 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### An offspring law -/

def frac (q : ℝ) : ℝ≥0 := Real.toNNReal (q - ⌊q⌋₊)

lemma frac_le_one (q : ℝ) : frac q ≤ 1 := by
  unfold frac
  rw [Real.toNNReal_le_one]
  have := Nat.lt_floor_add_one q
  linarith

def law (dt : ℝ) : OffspringLaw := fun a =>
  (PMF.bernoulli (frac (a * dt)) (frac_le_one _)).map
    fun b => bif b then ⌊a * dt⌋₊ + 2 else ⌊a * dt⌋₊ + 1

lemma law_zero (dt a : ℝ) : law dt a 0 = 0 := by
  rw [law, PMF.map_apply]
  simp [tsum_fintype]

lemma law_mean {dt a : ℝ} (h : 0 ≤ a * dt) :
    (∑' k : ℕ, (k : ℝ≥0∞) * law dt a k) = ENNReal.ofReal (1 + a * dt) := by
  have key : (∑' k : ℕ, (k : ℝ≥0∞) * law dt a k)
      = ∫⁻ k, (k : ℝ≥0∞) ∂(law dt a).toMeasure := by
    rw [lintegral_countable']
    exact tsum_congr fun k => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  rw [key, law, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_fintype]
  rw [Fintype.sum_bool, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp only [Bool.cond_true, Bool.cond_false]
  set m := ⌊a * dt⌋₊ with hm
  set p := frac (a * dt) with hp
  have hp1 : p ≤ 1 := frac_le_one _
  have hpr : (p : ℝ) = a * dt - m := by
    rw [hp, frac, Real.coe_toNNReal]
    exact sub_nonneg.mpr (Nat.floor_le h)
  have main : (((m + 2 : ℕ) : ℝ≥0) * p + ((m + 1 : ℕ) : ℝ≥0) * (1 - p))
      = Real.toNNReal (1 + a * dt) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by linarith)]
    push_cast [NNReal.coe_sub hp1]
    rw [hpr]; ring
  rw [ENNReal.ofReal, ← main]
  push_cast
  ring

lemma law_tail (dt a : ℝ) (j : ℕ) :
    (law dt a).toMeasure (Ici j) =
      if j ≤ ⌊a * dt⌋₊ + 1 then 1
      else if j = ⌊a * dt⌋₊ + 2 then (frac (a * dt) : ℝ≥0∞) else 0 := by
  rw [law, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) measurableSet_Ici]
  split_ifs with h1 h2
  · have : (fun b : Bool => bif b then ⌊a * dt⌋₊ + 2 else ⌊a * dt⌋₊ + 1) ⁻¹' Ici j = univ := by
      ext b; cases b <;> simp <;> omega
    rw [this]; exact measure_univ
  · have : (fun b : Bool => bif b then ⌊a * dt⌋₊ + 2 else ⌊a * dt⌋₊ + 1) ⁻¹' Ici j = {true} := by
      ext b; cases b <;> simp <;> omega
    rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.bernoulli_apply]
    rfl
  · have : (fun b : Bool => bif b then ⌊a * dt⌋₊ + 2 else ⌊a * dt⌋₊ + 1) ⁻¹' Ici j = ∅ := by
      ext b; cases b <;> simp <;> omega
    rw [this]; exact measure_empty

lemma law_valid {dt : ℝ} (hdt : 0 < dt) : ValidOffspring (law dt) dt := by
  refine ⟨fun a ha => ⟨law_zero dt a, law_mean (mul_pos ha hdt).le⟩, fun a b ha hab j => ?_⟩
  have hq : a * dt ≤ b * dt := mul_le_mul_of_nonneg_right hab hdt.le
  have hm : ⌊a * dt⌋₊ ≤ ⌊b * dt⌋₊ := Nat.floor_mono hq
  rw [law_tail, law_tail]
  by_cases h1 : j ≤ ⌊b * dt⌋₊ + 1
  · rw [if_pos h1]
    split_ifs
    · exact le_rfl
    · exact_mod_cast frac_le_one _
    · exact zero_le_one
  · have h1a : ¬ j ≤ ⌊a * dt⌋₊ + 1 := by omega
    rw [if_neg h1, if_neg h1a]
    by_cases h2 : j = ⌊a * dt⌋₊ + 2
    · have hmm : ⌊a * dt⌋₊ = ⌊b * dt⌋₊ := by omega
      have h2b : j = ⌊b * dt⌋₊ + 2 := by omega
      rw [if_pos h2, if_pos h2b]
      refine ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal ?_)
      rw [hmm]; linarith
    · rw [if_neg h2]; exact zero_le

/-! ### The refutation -/

lemma total_initial (dx : ℝ) (K : ℕ) (ω : Tape) :
    total dx (population K ω 0) = (K : ℝ≥0∞) := by
  simp [total, population, weight]

lemma count_weight_le (dx : ℝ) (pop : Population) (i : ℤ) (h : pop.count i ≠ 0) :
    weight dx i ≤ total dx pop := by
  have mem : i ∈ pop := List.count_pos_iff.mp (Nat.pos_of_ne_zero h)
  exact List.le_sum_of_mem (List.mem_map_of_mem mem)

theorem disproof : ¬ (type_of% @OMA.S_arxiv_2105_06985.main) := by
  intro claim
  have h := (claim rate rate_measurable rate_good 3 (by norm_num) 1 zero_le_one 3).2
  obtain ⟨δ, hδ, H⟩ := h (Iio (3 : EReal)) (Iio_mem_nhds value_lt) (1 / 2) (by norm_num)
  -- a mesh whose ratio is irrational
  obtain ⟨c, hcirr, hc0, hc⟩ := exists_irrational_btwn
    (show (0 : ℝ) < min δ (1 / 10) from lt_min hδ (by norm_num))
  set dt : ℝ := min (δ / 2) (1 / 10) with hdtdef
  have hdt : 0 < dt := lt_min (by linarith) (by norm_num)
  have hdtδ : dt < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdt10 : dt ≤ 1 / 10 := min_le_right _ _
  set dx : ℝ := c * dt with hdxdef
  have hdx : 0 < dx := mul_pos hc0 hdt
  have hc10 : c ≤ 1 / 10 := le_of_lt (lt_of_lt_of_le hc (min_le_right _ _))
  have hdxδ : dx < δ * dt :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hc (min_le_left _ _)) hdt
  obtain ⟨K₀, HK⟩ := H dt dx hdt hdtδ hdx hdxδ (law dt) (law_valid hdt)
  -- a large capacity
  set K : ℕ := max (max 2 K₀) ⌈Real.exp 100⌉₊ with hKdef
  have hKlarge : Real.exp 100 ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (Real.exp_pos _) hKlarge
  have hlog : 100 ≤ Real.log K := (Real.le_log_iff_exp_le hKpos).mpr hKlarge
  have bad := HK K (le_max_left _ _)
  set ε : ℝ := 3 / Real.log (K : ℝ) with hεdef
  have hε : 0 < ε := div_pos (by norm_num) (by linarith)
  have hε1 : ε ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog
  have hlogε : Real.log (K : ℝ) = 3 / ε := by
    rw [hεdef]; field_simp
  set n : ℕ := ⌊1 / (ε * dt)⌋₊ with hndef
  set i : ℤ := ⌊3 / (ε * dx)⌋ with hidef
  set P := tapeLaw rate (law dt) ε dt dx with hPdef
  have hεdt : 0 < ε * dt := mul_pos hε hdt
  have hn1 : 1 ≤ n := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hεdt]
    nlinarith
  -- the means: the line is only met at generation zero
  have mean : ∀ (k : ℕ) (j : ℤ) (q : ℝ), rate (ε * (k : ℝ) * dt) (ε * (j : ℝ) * dx) ≤ q →
      (∑' m : ℕ, (m : ℝ≥0∞) *
        law dt (rate (ε * (k : ℝ) * dt) (ε * (j : ℝ) * dx)) m)
        ≤ ENNReal.ofReal (Real.exp (q * dt)) := by
    intro k j q hq
    have h1 := one_le_rate (ε * (k : ℝ) * dt) (ε * (j : ℝ) * dx)
    rw [law_mean (mul_nonneg (by linarith) hdt.le)]
    apply ENNReal.ofReal_le_ofReal
    have := Real.add_one_le_exp (q * dt)
    have := mul_le_mul_of_nonneg_right hq hdt.le
    linarith
  have offline : ∀ (k : ℕ) (j : ℤ), 1 ≤ k →
      rate (ε * (k : ℝ) * dt) (ε * (j : ℝ) * dx) = 1 := by
    intro k j hk
    unfold rate
    rw [if_neg]
    intro heq
    have e : (j : ℝ) * c = 3 * (k : ℝ) := by
      have : (ε * dt) * ((j : ℝ) * c - 3 * (k : ℝ)) = 0 := by
        rw [hdxdef] at heq
        linear_combination heq
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hεdt.ne'
      · linarith
    have hj : j ≠ 0 := by
      intro h0
      rw [h0] at e
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp at e
      linarith
    have irr : Irrational ((j : ℝ) * c) := hcirr.intCast_mul hj
    rw [e] at irr
    exact irr ⟨3 * (k : ℚ), by push_cast; ring⟩
  set a : ℝ := dt + (9 * dt / 2 + 3 * dx / 2) with hadef
  have moment : ∀ k : ℕ, 1 ≤ k →
      (∫⁻ ω, total dx (population K ω k) ∂P)
        ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (dt + k * a)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        have s := one_step rate (law dt) ε dt dx hdt hdx K 0
          (ENNReal.ofReal (Real.exp (2 * dt)))
          (fun j => mean 0 j 2 (rate_le_two _ _))
        simp only [total_initial, lintegral_const, zero_add] at s
        have : P univ = 1 := by
          rw [hPdef]; unfold tapeLaw; exact measure_univ
        rw [← hPdef, this, mul_one] at s
        refine le_trans s (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
        congr 3
        rw [hadef]; push_cast; ring
    | succ k hk ih =>
        have s := one_step rate (law dt) ε dt dx hdt hdx K k
          (ENNReal.ofReal (Real.exp (1 * dt)))
          (fun j => mean k j 1 (le_of_eq (offline k j hk)))
        rw [← hPdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at s
        refine le_trans s (le_trans (mul_le_mul_right ih _) (le_of_eq ?_))
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        rw [hadef]; push_cast; ring
  -- Markov's inequality at the target site
  set occupied : Set Tape := {ω | (population K ω n).count i ≠ 0} with hocc
  have tm : Measurable (fun ω : Tape => total dx (population K ω n)) := by
    letI : MeasurableSpace Population := ⊤
    have pm : Measurable (fun ω : Tape => population K ω n) :=
      measurable_to_countable' fun l =>
        block_le _ _ (population_measurable K n l)
    exact (measurable_from_top (f := total dx)).comp pm
  have markov : weight dx i * P occupied
      ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (dt + n * a)) := by
    have sub : occupied ⊆ {ω | weight dx i ≤ total dx (population K ω n)} :=
      fun ω hω => count_weight_le dx _ _ hω
    exact le_trans (mul_le_mul_right (measure_mono sub) _)
      (le_trans (mul_meas_ge_le_lintegral₀ tm.aemeasurable _) (moment n hn1))
  have exponent : Real.log K + (dt + n * a) - 3 * dx * i ≤ -1 := by
    have hn : (n : ℝ) ≤ 1 / (ε * dt) := Nat.floor_le (by positivity)
    have hi : 3 / (ε * dx) - 1 ≤ (i : ℝ) := le_of_lt (Int.sub_one_lt_floor _)
    have ha : 0 ≤ a := by rw [hadef]; linarith
    have h1 : (n : ℝ) * a ≤ 1 / (ε * dt) * a := mul_le_mul_of_nonneg_right hn ha
    have h2 : 1 / (ε * dt) * a = (11 / 2 + 3 * c / 2) / ε := by
      rw [hadef, hdxdef]; field_simp; ring
    have h3 : 9 / ε - 3 * dx ≤ 3 * dx * i := by
      have h := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℝ) ≤ 3 * dx)
      have e : 3 * dx * (3 / (ε * dx) - 1) = 9 / ε - 3 * dx := by
        field_simp; ring
      linarith
    have h4 : (11 / 2 + 3 * c / 2) / ε ≤ (113 / 20) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h5 : 3 / ε + (113 / 20) / ε - 9 / ε = -((7 / 20) / ε) := by ring
    have h6 : 11 ≤ (7 / 20) / ε := by
      rw [le_div_iff₀ hε]; linarith
    have hdx1 : dx ≤ 1 / 100 := by
      have := mul_le_mul hc10 hdt10 hdt.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [hdxdef]; linarith
    rw [hlogε]
    linarith
  have small : P occupied ≤ ENNReal.ofReal (Real.exp (-1)) := by
    have wpos : weight dx i ≠ 0 := by
      unfold weight; simp [Real.exp_pos]
    have wtop : weight dx i ≠ ∞ := ENNReal.ofReal_ne_top
    have rhs : (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (dt + n * a))
        ≤ weight dx i * ENNReal.ofReal (Real.exp (-1)) := by
      have hK : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log K)) := by
        rw [Real.exp_log hKpos, ENNReal.ofReal_natCast]
      rw [hK, weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      linarith
    exact (ENNReal.mul_le_mul_iff_right wpos wtop).mp (le_trans markov rhs)
  -- the site is empty with probability at least one half
  have empty_sub : occupiedᶜ ⊆ {ω | logDensity 3 dt dx 1 3 K ω ∉ Iio (3 : EReal)} := by
    intro ω hω
    have h0 : (population K ω n).count i = 0 := by
      simpa [hocc] using hω
    have : logDensity 3 dt dx 1 3 K ω = ⊤ := by
      unfold logDensity
      simp only [← hεdef, ← hndef, ← hidef, h0, if_true]
    simp [this]
  have one : (1 : ℝ≥0∞) ≤ P occupied + P occupiedᶜ := by
    have : P univ = 1 := by
      rw [hPdef]; unfold tapeLaw; exact measure_univ
    rw [← this, ← Set.union_compl_self occupied]
    exact measure_union_le _ _
  have half1 : ENNReal.ofReal (Real.exp (-1)) ≤ ENNReal.ofReal (1 / 2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have lt : P occupied + P occupiedᶜ
      < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
    ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans small half1)) (le_trans small half1)
      (lt_of_le_of_lt (measure_mono empty_sub) bad)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at lt
  norm_num at lt
  exact absurd (lt_of_le_of_lt one lt) (lt_irrefl _)

end

end Refute2105

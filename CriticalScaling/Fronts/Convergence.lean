import CriticalScaling.Fronts.Upper
import CriticalScaling.Fronts.Lower

/-! Convergence in probability of the rightmost particle to the edge of the
finite critical profile, expressed by its two deviation events. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

private def stationary : Path where
  pos _ := 0
  velocity _ := 0
  locallySquareIntegrable _ _ := memLp_const 0
  primitive _ _ := by simp

private lemma zero_has_finite_profile (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t R : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 ≤ r s y ∧ r s y ≤ R) :
    cutoffValue r κ t 0 ≠ ⊤ := by
  have habs (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |r s y| ≤ R := by
    rw [abs_of_nonneg (hb s hs y).1]
    exact (hb s hs y).2
  have hi (z : Path) := integrand_integrable hr habs ht (z := z)
  have hc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
      cost r t stationary b - cost r t stationary a ≤ 0 := by
    rw [← action_eq (hi stationary) ⟨ha, hab.trans hbt⟩ ⟨ha.trans hab, hbt⟩]
    have hiab := (hi stationary).mono_set (show uIcc a b ⊆ uIcc 0 t from by
      rw [uIcc_of_le hab, uIcc_of_le ht]
      exact Icc_subset_Icc ha hbt)
    have h := intervalIntegral.integral_mono_on hab hiab
      (intervalIntegrable_const (c := (0 : ℝ))) (fun s hs => by
        have hrate := (hb (t - s) (sub_nonneg.mpr (hs.2.trans hbt)) 0).1
        simpa [integrand, stationary] using hrate)
    simpa [action, integrand] using h
  have hprefix (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : cost r t stationary s ≤ 0 := by
    simpa only [cost, intervalIntegral.integral_same, sub_zero] using hc 0 s le_rfl hs.1 hs.2
  have hv := value_le ht hi stationary rfl rfl
    (fun a b ha hab hbt => (hc a b ha hab hbt).trans_lt hκ) hprefix
  exact (hv.trans_lt (EReal.coe_lt_top (0 : ℝ))).ne

/-- In the critical iterated limit, the rightmost particle lies within
any positive tolerance of the edge of the finite profile, with probability
tending to one. The first deviation event also includes an empty population. -/
theorem rightmost_front_converges (r : Growth) (hr : Measurable (Function.uncurry r))
    (cr : ContinuousRate r) {κ t a η : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (ha : 0 < a) (hη : 0 < η) :
    let edge := sSup {y : ℝ | cutoffValue r κ t y ≠ ⊤}
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        let ε := κ / Real.log (K : ℝ)
        let n := ⌊t / (ε * dt)⌋₊
        tapeLaw r ν ε dt dx
          {ω | (∀ j ∈ population K ω n, ε * dx * (j : ℝ) ≤ edge - a) ∨
            (∃ j ∈ population K ω n, edge + a < ε * dx * (j : ℝ))} < ENNReal.ofReal η := by
  dsimp only
  let F : Set ℝ := {y | cutoffValue r κ t y ≠ ⊤}
  let edge := sSup F
  have hcr := cr
  obtain ⟨_, r0, R, hr0, hbounds⟩ := hcr
  have hR : 0 ≤ R := (hr0.le.trans (hbounds 0 le_rfl 0).1).trans (hbounds 0 le_rfl 0).2
  have hb (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : 0 ≤ r s y ∧ r s y ≤ R :=
    ⟨hr0.le.trans (hbounds s hs y).1, (hbounds s hs y).2⟩
  have habs (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |r s y| ≤ R := by
    rw [abs_of_nonneg (hb s hs y).1]
    exact (hb s hs y).2
  let B := 2 * t * (κ + t * R)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hF : F.Nonempty := ⟨0, zero_has_finite_profile r hr hκ ht.le hb⟩
  have hFB : BddAbove F := by
    refine ⟨B + 1, fun y hy => ?_⟩
    have hy2 : y ^ 2 < B := finite_profile_displacement r hr ht habs hy
    by_contra! hle
    have hsq : (B + 1) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hB0]) hle.le 2
    nlinarith only [hy2, hsq, sq_nonneg B, hB0]
  obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hFB hF).mp (sub_lt_self edge ha)
  obtain ⟨δl, hδl, lower⟩ := front_left_of_finite_profile r hr cr hκ ht.le hxy hy (half_pos hη)
  obtain ⟨δu, hδu, upper⟩ := infinite_profile_simultaneously_vacant r hr cr hκ ht (half_pos hη)
  refine ⟨min δl δu, lt_min hδl hδu, fun dt dx hd hdδ hdx hdxδ ν hν => ?_⟩
  have hdl := hdδ.trans_le (min_le_left _ _)
  have hdu := hdδ.trans_le (min_le_right _ _)
  have hxl := hdxδ.trans_le (mul_le_mul_of_nonneg_right (min_le_left δl δu) hd.le)
  have hxu := hdxδ.trans_le (mul_le_mul_of_nonneg_right (min_le_right δl δu) hd.le)
  filter_upwards [lower dt dx hd hdl hdx hxl ν hν, upper dt dx hd hdu hdx hxu ν hν]
    with K hl hu
  dsimp only at hl hu ⊢
  let ε := κ / Real.log (K : ℝ)
  let n := ⌊t / (ε * dt)⌋₊
  let P := tapeLaw r ν ε dt dx
  let L : Set Tape := {ω | ∀ j ∈ population K ω n, ε * dx * (j : ℝ) ≤ edge - a}
  let U : Set Tape := {ω | ∃ j ∈ population K ω n, cutoffValue r κ t (ε * dx * (j : ℝ)) = ⊤}
  have hcover : {ω | (∀ j ∈ population K ω n, ε * dx * (j : ℝ) ≤ edge - a) ∨
      (∃ j ∈ population K ω n, edge + a < ε * dx * (j : ℝ))} ⊆ L ∪ U := by
    rintro ω (hleft | ⟨j, hj, hloc⟩)
    · exact Or.inl hleft
    · refine Or.inr ⟨j, hj, ?_⟩
      by_contra hnot
      have hloc' : ε * dx * (j : ℝ) ≤ edge :=
        le_csSup hFB (show ε * dx * (j : ℝ) ∈ F from hnot)
      linarith only [ha, hloc, hloc']
  change P _ < _
  refine ((measure_mono hcover).trans (measure_union_le L U)).trans_lt ?_
  have hs := ENNReal.add_lt_add (show P L < _ from hl) (show P U < _ from hu)
  rwa [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves] at hs

end

end Lip2105

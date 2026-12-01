import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Comparison with a scalar integral curve when the upper increment inequality
has a uniform additive error on each time window. -/

namespace Lip2105

open MeasureTheory Set

theorem position_le_of_uniform_window_error {f X g : ℝ → ℝ} {t L δ : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : Continuous f) (hX : Continuous X) (hg : Continuous g) (hzero : f 0 = X 0)
    (hlocal : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      (f b - X b) - (f a - X a) ≤ (∫ u in a..b, g u) + δ)
    (hfield : ∀ s ∈ Icc (0 : ℝ) t, X s ≤ f s → g s ≤ L * (f s - X s)) :
    f t ≤ X t + δ * Real.exp (L * t) := by
  let d : ℝ → ℝ := fun u => f u - X u
  let p : ℝ → ℝ := fun u => L * max (d u) 0
  let G : ℝ → ℝ := fun s => δ + ∫ u in (0 : ℝ)..s, p u
  have hd : Continuous d := hf.sub hX
  have hp : Continuous p := continuous_const.mul (hd.max continuous_const)
  have hp0 (s : ℝ) : 0 ≤ p s := mul_nonneg hL (le_max_right _ _)
  have hG (s : ℝ) (hs : 0 ≤ s) : 0 ≤ G s :=
    add_nonneg hδ (intervalIntegral.integral_nonneg hs (fun u _ => hp0 u))
  have d_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : d s ≤ G s := by
    by_cases hds : 0 < d s
    · let Z := Icc (0 : ℝ) s ∩ d ⁻¹' {0}
      have hZ : IsCompact Z :=
        isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_singleton.preimage hd))
          inter_subset_left
      have hz0 : (0 : ℝ) ∈ Z := ⟨⟨le_rfl, hs.1⟩, by simp [d, hzero]⟩
      let a := sSup Z
      have ha : a ∈ Z := hZ.sSup_mem ⟨0, hz0⟩
      have ha0 : 0 ≤ a := ha.1.1
      have has : a ≤ s := ha.1.2
      have hda : d a = 0 := ha.2
      have hnonneg (u : ℝ) (hu : u ∈ Icc a s) : 0 ≤ d u := by
        by_contra! hdu
        obtain ⟨v, hv, heq⟩ := (intermediate_value_Icc hu.2 hd.continuousOn)
          (show (0 : ℝ) ∈ Icc (d u) (d s) from ⟨hdu.le, hds.le⟩)
        have hvZ : v ∈ Z := ⟨⟨ha0.trans (hu.1.trans hv.1), hv.2⟩, heq⟩
        have hval : v ≤ a := le_csSup hZ.bddAbove hvZ
        have heu : v = u := le_antisymm (hval.trans hu.1) hv.1
        rw [heu] at heq
        rw [heq] at hdu
        exact lt_irrefl _ hdu
      have hgp : (∫ u in a..s, g u) ≤ ∫ u in a..s, p u :=
        intervalIntegral.integral_mono_on has (hg.intervalIntegrable a s)
          (hp.intervalIntegrable a s) (fun u hu => by
            have hdu := hnonneg u hu
            rw [show p u = L * d u from congrArg (L * ·) (max_eq_left hdu)]
            exact hfield u ⟨ha0.trans hu.1, hu.2.trans hs.2⟩ (sub_nonneg.mp hdu))
      have hnonnegA := intervalIntegral.integral_nonneg (μ := volume) ha0 (fun u _ => hp0 u)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hp.intervalIntegrable 0 a) (hp.intervalIntegrable a s)
      have hstep := hlocal a s ha0 has hs.2
      change d s - d a ≤ _ at hstep
      dsimp [G]
      linarith only [hda, hgp, hnonnegA, hadd, hstep]
    · exact (le_of_not_gt hds).trans (hG s hs.1)
  have hderiv (s : ℝ) : HasDerivAt G (p s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 s)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter
      hp.continuousAt).const_add δ
  have bound : ∀ s ∈ Ico (0 : ℝ) t, ‖p s‖ ≤ L * ‖G s‖ + 0 := by
    intro s hs
    rw [Real.norm_of_nonneg (hp0 s), Real.norm_of_nonneg (hG s hs.1), add_zero]
    exact mul_le_mul_of_nonneg_left
      (max_le (d_le s ⟨hs.1, hs.2.le⟩) (hG s hs.1)) hL
  have hG0 : ‖G 0‖ ≤ δ := by simp [G, Real.norm_eq_abs, abs_of_nonneg hδ]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).hasDerivWithinAt) hG0 bound t ⟨ht, le_rfl⟩
  rw [Real.norm_of_nonneg (hG t ht), gronwallBound_ε0, sub_zero] at hgr
  have ht' := (d_le t ⟨ht, le_rfl⟩).trans hgr
  exact sub_le_iff_le_add'.mp ht'

/-- If an increment estimate holds on all windows of length at most h,
split at midpoints to obtain the estimate on windows of length at most
2^n * h. Only the error per window is multiplied by 2^n. -/
theorem window_increment_of_short_windows {f q : ℝ → ℝ} {t h α β : ℝ}
    (hq : Continuous q)
    (hlocal : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a ≤ h →
      f b - f a ≤ (∫ u in a..b, q u) + α * (b - a) + β)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (hlen : b - a ≤ (2 : ℝ) ^ n * h) :
    f b - f a ≤ (∫ u in a..b, q u) + α * (b - a) + (2 : ℝ) ^ n * β := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hlen ⊢
    exact hlocal a b ha hab hb hlen
  | succ n ih =>
    let c := (a + b) / 2
    have hac : a ≤ c := by dsimp [c]; linarith only [hab]
    have hcb : c ≤ b := by dsimp [c]; linarith only [hab]
    rw [pow_succ, show (2 : ℝ) ^ n * 2 * h = 2 * ((2 : ℝ) ^ n * h) by ring] at hlen
    have hl : c - a ≤ (2 : ℝ) ^ n * h := by dsimp [c]; linarith only [hlen]
    have hr : b - c ≤ (2 : ℝ) ^ n * h := by dsimp [c]; linarith only [hlen]
    have hleft := ih ha hac (hcb.trans hb) hl
    have hright := ih (ha.trans hac) hcb hb hr
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hq.intervalIntegrable a c) (hq.intervalIntegrable c b)
    rw [pow_succ, show (2 : ℝ) ^ n * 2 * β = 2 * ((2 : ℝ) ^ n * β) by ring]
    linarith only [hleft, hright, hadd]

end Lip2105

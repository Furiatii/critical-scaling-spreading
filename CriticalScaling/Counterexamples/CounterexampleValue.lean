import CriticalScaling.Continuous.Concentrate
import CriticalScaling.Counterexamples.MovingLine

/-! Exact evaluation of the stopping value at the counterexample point. -/

namespace Refute2105

open Set MeasureTheory OMA.S_arxiv_2105_06985 Lip2105

private lemma rate_abs_bound (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |rate s y| ≤ 2 := by
  rw [abs_of_nonneg (zero_le_one.trans (one_le_rate s y))]
  exact rate_le_two s y

private lemma integral_at_witness (z : Path) (hz0 : z.pos 0 = 3) (hzt : z.pos 1 = 0) :
    (5 / 2 : ℝ) ≤ action rate 1 z 0 1 := by
  have hi := integrand_integrable rate_measurable rate_abs_bound zero_le_one z
  have hsq := sq_integrable z (a := 0) (b := 1) le_rfl zero_le_one
  have hdisp := disp_sq z (a := 0) (b := 1) le_rfl zero_le_one
  rw [hz0, hzt, energy_zero, sub_zero, sub_zero] at hdisp
  have hlower : (∫ u in (0 : ℝ)..1, (z.velocity u)^2 / 2 - 2) ≤ action rate 1 z 0 1 := by
    exact intervalIntegral.integral_mono_on zero_le_one (hsq.sub intervalIntegrable_const) hi
      (fun u _ => sub_le_sub_left (rate_le_two (1 - u) (z.pos u)) _)
  have hsep : (∫ u in (0 : ℝ)..1, (z.velocity u)^2 / 2 - 2) = energy z 1 - 2 := by
    rw [intervalIntegral.integral_sub hsq intervalIntegrable_const]
    simp [energy]
  rw [hsep] at hlower
  linarith only [hdisp, hlower]

/-- The variational formula predicts exactly 5/2 for any cutoff strictly above 5/2. -/
theorem witness_cutoffValue_eq_of_gt {κ : ℝ} (hκ : (5 / 2 : ℝ) < κ) :
    cutoffValue rate κ 1 3 = ((5 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · have hR (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |rate s y| ≤ 2 := by
      rw [abs_of_nonneg (zero_le_one.trans (one_le_rate s y))]
      exact rate_le_two s y
    have hi := integrand_integrable rate_measurable hR zero_le_one
    refine value_le zero_le_one hi line (by simp [line]) (by simp [line]) ?_ ?_
    · intro a b ha hab hb
      rw [← action_eq (hi line) ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩, line_action]
      linarith only [ha, hb, hκ]
    · intro s hs
      have hc : cost rate 1 line s = action rate 1 line 0 s := by
        rw [action_eq (hi line) ⟨le_rfl, zero_le_one⟩ hs]
        simp [cost]
      rw [hc, line_action, sub_zero]
      nlinarith only [hs.2]
  · unfold cutoffValue
    let τ : {τ : Path → ℝ // IsStoppingRule 1 τ} :=
      ⟨fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ _ => rfl⟩⟩
    refine (le_sInf ?_).trans (le_sSup (mem_range_self τ))
    rintro _ ⟨z, hz0, hzt, _, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (integral_at_witness z hz0 hzt)

/-- Exact value at the original witness with cutoff 3. -/
theorem witness_cutoffValue_eq : cutoffValue rate 3 1 3 = ((5 / 2 : ℝ) : EReal) :=
  witness_cutoffValue_eq_of_gt (by norm_num)

end Refute2105

import CriticalScaling.Counterexamples.MovingLine

/-! Exponential weight at a single site after a rounded Gaussian jump. -/

namespace Refute2105

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2105_06985
open scoped ENNReal

theorem tilted_atom_bound {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (j : ℤ) :
    (∫⁻ z, (if z = j then weight dx z else 0) ∂migrationLaw dt dx) ≤
      ENNReal.ofReal (dx / Real.sqrt dt) *
        ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2)) := by
  let A := Ico (dx * ((j : ℝ) - 1 / 2)) (dx * ((j : ℝ) + 1 / 2))
  let c := ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2) / Real.sqrt dt)
  have hm : Measurable (gaussianJumpIndex dx) := by unfold gaussianJumpIndex; fun_prop
  have hcase : Measurable (fun z : ℝ =>
      if gaussianJumpIndex dx z = j then weight dx (gaussianJumpIndex dx z) else 0) :=
    (measurable_of_countable (fun z : ℤ => if z = j then weight dx z else 0)).comp hm
  have hv : Real.toNNReal dt ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hdt)
  have hcell (z : ℝ) (hz : gaussianJumpIndex dx z = j) : z ∈ A := by
    unfold gaussianJumpIndex at hz
    obtain ⟨hl, hu⟩ := Int.floor_eq_iff.mp hz
    have hl' : (j : ℝ) - 1/2 ≤ z/dx := by linarith
    have hu' : z/dx < (j : ℝ) + 1/2 := by linarith
    exact ⟨by simpa [mul_comm] using (le_div_iff₀ hdx).mp hl',
      by simpa [mul_comm] using (div_lt_iff₀ hdx).mp hu'⟩
  unfold migrationLaw
  rw [lintegral_map (measurable_of_countable _) hm, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hcase]
  have hpoint (z : ℝ) :
      gaussianPDF 0 (Real.toNNReal dt) z *
        (if gaussianJumpIndex dx z = j then weight dx (gaussianJumpIndex dx z) else 0)
      ≤ A.indicator (fun _ => c) z := by
    by_cases hz : gaussianJumpIndex dx z = j
    · have hmem := hcell z hz
      rw [if_pos hz, hz, indicator_of_mem hmem]
      unfold gaussianPDF gaussianPDFReal weight c
      rw [Real.coe_toNNReal _ hdt.le, sub_zero,
        ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div]
      have hnorm : Real.sqrt dt ≤ Real.sqrt (2 * Real.pi * dt) := by
        apply Real.sqrt_le_sqrt
        have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
        simpa using mul_le_mul_of_nonneg_right hp hdt.le
      have hpos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
      have hinv := one_div_le_one_div_of_le hpos hnorm
      have hleft : dx * (j : ℝ) ≤ z + dx / 2 := by dsimp [A] at hmem; linarith [hmem.1]
      have hs : 3 * z - z^2 / (2*dt) ≤ 9 * dt / 2 := by
        have hid : 3 * z - z^2/(2*dt) = 9 * dt / 2 - (z - 3*dt)^2/(2*dt) := by
          field_simp
          ring
        rw [hid]
        exact sub_le_self _ (by positivity)
      have he : -z ^ 2 / (2 * dt) + 3 * dx * (j : ℝ) ≤ 9 * dt / 2 + 3 * dx / 2 := by
        have hj : 3 * dx * (j : ℝ) ≤ 3 * (z + dx / 2) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hleft
            (by norm_num : 0 ≤ (3 : ℝ))
        rw [neg_div]
        linarith only [hj, hs]
      rw [mul_assoc, ← Real.exp_add]
      refine (mul_le_mul hinv (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
        (by positivity)).trans_eq ?_
      ring
    · simp [hz]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
  have hlength : dx * ((j : ℝ) + 1 / 2) - dx * ((j : ℝ) - 1 / 2) = dx := by ring
  rw [hlength]
  unfold c
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

end Refute2105

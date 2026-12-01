import CriticalScaling.Continuous.Concentrate

/-! A displacement estimate on one time interval for comparison with the ODE. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- The action budget and a bound on the speed on a time interval control
the displacement, with an excess at most `κ / M`. -/
theorem interval_displacement_of_cost (r : Growth) (hr : Measurable (Function.uncurry r))
    (z : Path) {κ t a b R M : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R) (hM : 0 < M)
    (hspeed : ∀ s ∈ Icc a b, r (t - s) (z.pos s) ≤ M ^ 2 / 2)
    (hcost : cost r t z b - cost r t z a ≤ κ) :
    |z.pos b - z.pos a| ≤ M * (b - a) + κ / M := by
  have hb := ha.trans hab
  have ht := hb.trans hbt
  have ha' : a ∈ Icc (0 : ℝ) t := ⟨ha, hab.trans hbt⟩
  have hb' : b ∈ Icc (0 : ℝ) t := ⟨hb, hbt⟩
  have hi := integrand_integrable hr hR ht (z := z)
  have hiab := hi.mono_set (show uIcc a b ⊆ uIcc 0 t from by
    rw [uIcc_of_le hab, uIcc_of_le ht]
    exact Icc_subset_Icc ha hbt)
  have hsq := sq_integrable z ha hb
  have hrate : IntervalIntegrable (fun s => r (t - s) (z.pos s)) volume a b := by
    simpa only [integrand, sub_sub_cancel] using hsq.sub hiab
  have hgrowth : (∫ s in a..b, r (t - s) (z.pos s)) ≤ (b - a) * (M ^ 2 / 2) := by
    calc
      _ ≤ (b - a) * M ^ 2 / 2 := by
        simpa using intervalIntegral.integral_mono_on hab hrate intervalIntegrable_const hspeed
      _ = _ := by ring
  have hsep : action r t z a b = energy z b - energy z a - ∫ s in a..b, r (t - s) (z.pos s) := by
    rw [energy_sub z ha hb]
    exact intervalIntegral.integral_sub hsq hrate
  have he : energy z b - energy z a ≤ κ + (b - a) * (M ^ 2 / 2) := by
    rw [← action_eq hi ha' hb', hsep] at hcost
    linarith only [hcost, hgrowth]
  have hdisp := disp_sq z ha hab
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have hRHS : 0 ≤ M * (b - a) + κ / M := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hRHS).mp
  rw [sq_abs]
  calc
    _ ≤ 2 * (energy z b - energy z a) * (b - a) := hdisp
    _ ≤ 2 * (κ + (b - a) * (M ^ 2 / 2)) * (b - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) hlen
    _ ≤ (M * (b - a) + κ / M) ^ 2 := by
      have hproduct : M * (κ / M) = κ := by field_simp
      have heq : (M * (b - a) + κ / M) ^ 2 =
          2 * (κ + (b - a) * (M ^ 2 / 2)) * (b - a) + (κ / M) ^ 2 := by
        calc
          _ = (M * (b - a)) ^ 2 + 2 * (b - a) * (M * (κ / M)) + (κ / M) ^ 2 := by ring
          _ = _ := by rw [hproduct]; ring
      rw [heq]
      exact le_add_of_nonneg_right (sq_nonneg _)

end Lip2105

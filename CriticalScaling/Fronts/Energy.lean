import CriticalScaling.Continuous.Concentrate

/-! A deterministic bound on the endpoints with finite critical profile. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- A finite critical value supplies a path with strictly less than `κ`
action on every subinterval. -/
theorem finite_profile_has_viable_path (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t x R : ℝ} (ht : 0 ≤ t)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (hx : cutoffValue r κ t x ≠ ⊤) :
    ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t z b - cost r t z a < κ := by
  have hi (z : Path) := integrand_integrable hr hR ht (z := z)
  have hc (z : Path) := cost_continuous (hi z) ht
  let τ := firstHit r t κ
  let S : Set EReal := {v | ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
    (∀ a ∈ Icc (0 : ℝ) (τ z), action r t z a (τ z) < κ) ∧ v = (action r t z 0 (τ z) : EReal)}
  have hs : sInf S ≤ cutoffValue r κ t x := by
    unfold cutoffValue
    exact le_sSup ⟨⟨τ, firstHit_isStoppingRule ht hc⟩, rfl⟩
  have hS : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, sInf_empty] at hs
    exact hx (top_le_iff.mp hs)
  obtain ⟨_, z, hz0, hzt, hadm, _⟩ := hS
  refine ⟨z, hz0, hzt, fun a b ha hab hbt => ?_⟩
  by_contra hge
  have nonempty : (hits r t κ z).Nonempty :=
    ⟨b, ⟨ha.trans hab, hbt⟩, a, ⟨ha, hab⟩, not_lt.mp hge⟩
  obtain ⟨hs, c, hcm, hk⟩ := (hits_compact (hc z)).sInf_mem nonempty
  have hτ : τ z = sInf (hits r t κ z) := by
    unfold τ firstHit
    rw [if_pos nonempty]
  have hc' := hadm c (show c ∈ Icc 0 (τ z) by rwa [hτ])
  rw [hτ, action_eq (hi z) ⟨hcm.1, hcm.2.trans hs.2⟩ hs] at hc'
  exact hk.not_gt hc'

/-- The displacement of every point with finite value respects the energy budget. -/
theorem finite_profile_displacement (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t x R : ℝ} (ht : 0 < t)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (hx : cutoffValue r κ t x ≠ ⊤) : x ^ 2 < 2 * t * (κ + t * R) := by
  obtain ⟨z, hz0, hzt, hviable⟩ := finite_profile_has_viable_path r hr ht.le hR hx
  have hact := hviable 0 t le_rfl ht.le le_rfl
  have hsq := sq_integrable z (a := 0) (b := t) le_rfl ht.le
  have hi := integrand_integrable hr hR ht.le (z := z)
  have hrate : IntervalIntegrable (fun s => r (t - s) (z.pos s)) volume 0 t := by
    simpa only [integrand, sub_sub_cancel] using hsq.sub hi
  have hrateBound : (∫ s in (0 : ℝ)..t, r (t - s) (z.pos s)) ≤ t * R := by
    have hle := intervalIntegral.integral_mono_on ht.le hrate
      (intervalIntegrable_const (c := R)) (fun s (hs : s ∈ Icc 0 t) =>
        (le_abs_self _).trans (hR _ (sub_nonneg.mpr hs.2) _))
    simpa using hle
  have hsep : cost r t z t = energy z t - ∫ s in (0 : ℝ)..t, r (t - s) (z.pos s) :=
    intervalIntegral.integral_sub hsq hrate
  rw [hsep, show cost r t z 0 = 0 by simp [cost], sub_zero] at hact
  have hen : energy z t < κ + t * R := by linarith only [hact, hrateBound]
  have hdisp := disp_sq z (a := 0) (b := t) le_rfl ht.le
  rw [hz0, hzt, energy_zero, sub_zero, sub_zero, zero_sub, neg_sq] at hdisp
  nlinarith only [hdisp, mul_lt_mul_of_pos_right hen ht]

end Lip2105

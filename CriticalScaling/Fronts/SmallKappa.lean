import CriticalScaling.Fronts.Energy
import CriticalScaling.Fronts.OdeStep
import CriticalScaling.Fronts.OdeComparison

/-! Quantitative upper comparison with the ODE for the finite critical profile. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- The endpoint of any finite-profile path is at most the ODE position plus
an error that splits into a mesh term and a term proportional to the cutoff. -/
theorem finite_profile_le_ode_add_error (r : Growth)
    (hr : Measurable (Function.uncurry r))
    {κ t x R m M L : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hm : 0 < m) (hL : 0 ≤ L)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (φ : ℝ → ℝ → ℝ) (hφc : Continuous (Function.uncurry φ))
    (hφ : ∀ s ∈ Icc (0 : ℝ) t, ∀ y, m ≤ φ s y ∧ φ s y ≤ M ∧ r s y = (φ s y)^2 / 2)
    (hlip : ∀ s ∈ Icc (0 : ℝ) t, ∀ u ∈ Icc (0 : ℝ) t, ∀ y w : ℝ,
      |φ s y - φ u w| ≤ L * (|s - u| + |y - w|))
    (X : ℝ → ℝ) (hX : Continuous X) (hX0 : X 0 = 0)
    (hXint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      X b - X a = ∫ u in a..b, φ u (X u))
    (hx : cutoffValue r κ t x ≠ ⊤) (n : ℕ) :
    x ≤ X t + (2 * L * ((1 + M) * (t / (2 : ℝ)^n) + κ / M) * t
      + (2 : ℝ)^n * (κ / m)) * Real.exp (L * t) := by
  obtain ⟨z, hz0, hzt, hviable⟩ := finite_profile_has_viable_path r hr ht hR hx
  have hM : 0 < M := (hm.trans_le (hφ 0 ⟨le_rfl, ht⟩ 0).1).trans_le
    (hφ 0 ⟨le_rfl, ht⟩ 0).2.1
  have hpos : ContinuousOn z.pos (Icc (0 : ℝ) t) := by
    have hv : IntegrableOn z.velocity (uIcc (0 : ℝ) t) := by
      rw [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact velocity_integrable z ht
    have hp := intervalIntegral.continuousOn_primitive_interval hv
    rw [uIcc_of_le ht] at hp
    exact (continuousOn_const.add hp).congr (fun s hs => z.primitive s hs.1)
  let clamp : ℝ → ℝ := fun s => min t (max (t - s) 0)
  let f : ℝ → ℝ := fun s => z.pos (clamp s)
  have hf : Continuous f :=
    hpos.comp_continuous (continuous_const.min ((continuous_const.sub continuous_id).max continuous_const))
      (fun s => ⟨le_min ht (le_max_right _ _), min_le_left _ _⟩)
  have hf_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : f s = z.pos (t - s) := by
    dsimp [f, clamp]
    rw [max_eq_left (sub_nonneg.mpr hs.2), min_eq_right (sub_le_self _ hs.1)]
  have f0 : f 0 = 0 := by rw [hf_eq 0 ⟨le_rfl, ht⟩, sub_zero, hzt]
  have ft : f t = x := by rw [hf_eq t ⟨ht, le_rfl⟩, sub_self, hz0]
  let q : ℝ → ℝ := fun s => φ s (f s)
  let qX : ℝ → ℝ := fun s => φ s (X s)
  have hq : Continuous q := hφc.comp (continuous_id.prodMk hf)
  have hqX : Continuous qX := hφc.comp (continuous_id.prodMk hX)
  have displacement (a b U : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t)
      (hU : 0 < U) (hqU : ∀ s ∈ Icc a b, q s ≤ U) :
      |f b - f a| ≤ U * (b - a) + κ / U := by
    have htb : 0 ≤ t - b := sub_nonneg.mpr hb
    have hta : t - a ≤ t := sub_le_self _ ha
    have htba : t - b ≤ t - a := sub_le_sub_left hab _
    have he := interval_displacement_of_cost r hr z hκ htb htba hta hR hU
      (fun u hu => by
        have hs : t - u ∈ Icc a b := ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
        have hs' : t - u ∈ Icc (0 : ℝ) t := ⟨ha.trans hs.1, hs.2.trans hb⟩
        have hv := hqU (t - u) hs
        have hf' := hf_eq (t - u) hs'
        rw [sub_sub_cancel] at hf'
        change φ (t - u) (f (t - u)) ≤ U at hv
        rw [← hf', (hφ (t - u) hs' (f (t - u))).2.2]
        have hnonneg := hm.le.trans (hφ (t - u) hs' (f (t - u))).1
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnonneg hv 2) zero_le_two)
      (hviable (t - b) (t - a) htb htba hta).le
    rw [hf_eq b ⟨ha.trans hab, hb⟩, hf_eq a ⟨ha, hab.trans hb⟩, abs_sub_comm]
    rwa [show (t - a) - (t - b) = b - a by ring] at he
  let h := t / (2 : ℝ)^n
  let B := L * ((1 + M) * h + κ / M)
  have hn : 0 < (2 : ℝ)^n := by positivity
  have hh : 0 ≤ h := div_nonneg ht hn.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hshort (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hlen : b - a ≤ h) :
      f b - f a ≤ (∫ u in a..b, q u) + (2 * B) * (b - a) + κ / m := by
    have ha' : a ∈ Icc (0 : ℝ) t := ⟨ha, hab.trans hb⟩
    have hosc (s : ℝ) (hs : s ∈ Icc a b) : |q s - q a| ≤ B := by
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨ha.trans hs.1, hs.2.trans hb⟩
      have hsa : s - a ≤ h := (sub_le_sub_right hs.2 a).trans hlen
      have hfa := displacement a s M ha hs.1 hs'.2 hM
        (fun u hu => (hφ u ⟨ha.trans hu.1, hu.2.trans hs'.2⟩ (f u)).2.1)
      have hfa' := hfa.trans (add_le_add (mul_le_mul_of_nonneg_left hsa hM.le) (le_refl (κ / M)))
      have hl := hlip s hs' a ha' (f s) (f a)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hl
      refine hl.trans (mul_le_mul_of_nonneg_left ?_ hL)
      linarith only [hsa, hfa', show (1 + M) * h = h + M * h by ring]
    let U := q a + B
    have hma : m ≤ q a := (hφ a ha' (f a)).1
    have hmU : m ≤ U := le_trans hma (le_add_of_nonneg_right hB)
    have hU : 0 < U := hm.trans_le hmU
    have hdisp := (le_abs_self (f b - f a)).trans (displacement a b U ha hab hb hU
      (fun s hs => by
        have h := (abs_le.mp (hosc s hs)).2
        dsimp [U]
        linarith only [h]))
    have hbeta : κ / U ≤ κ / m := div_le_div_of_nonneg_left hκ hm hmU
    have hint : (∫ u in a..b, (U - 2 * B)) ≤ ∫ u in a..b, q u :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (hq.intervalIntegrable a b)
        (fun s hs => by
          have h := (abs_le.mp (hosc s hs)).1
          dsimp [U]
          linarith only [h])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hid : (b - a) * (U - 2 * B) = U * (b - a) - (2 * B) * (b - a) := by ring
    linarith only [hint, hdisp, hbeta, hid]
  have hmesh : (2 : ℝ)^n * h = t := by dsimp [h]; field_simp
  have hδ : 0 ≤ 2 * B * t + (2 : ℝ)^n * (κ / m) := by positivity
  have hs := position_le_of_uniform_window_error (g := fun s => q s - qX s) ht hL hδ hf hX
    (hq.sub hqX) (f0.trans hX0.symm)
    (fun a b ha hab hb => by
      have hlen : b - a ≤ (2 : ℝ)^n * h := by rw [hmesh]; linarith only [ha, hb]
      have hin := window_increment_of_short_windows hq hshort n ha hab hb hlen
      have hbound := mul_le_mul_of_nonneg_left (show b - a ≤ t by linarith only [ha, hb])
        (show 0 ≤ 2 * B by positivity)
      rw [intervalIntegral.integral_sub (hq.intervalIntegrable a b) (hqX.intervalIntegrable a b)]
      have hX' : X b - X a = ∫ u in a..b, qX u := hXint a b ha hab hb
      linarith only [hin, hbound, hX'])
    (fun s hs hle => by
      have h := hlip s hs s hs (f s) (X s)
      rw [sub_self, abs_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact (le_abs_self _).trans h)
  rw [ft] at hs
  simpa only [B, h, mul_assoc] using hs

end Lip2105

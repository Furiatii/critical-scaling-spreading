import CriticalScaling.Jumps.Periodic

/-! The critical profile for monotone spatial rates, including continuously moving jumps. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped Topology

/-- Continuous lower and upper translates of a moving monotone profile,
with an explicit common displacement. -/
theorem moving_monotone_envelopes {ρ γ : ℝ → ℝ} {direction r0 R : ℝ}
    (hρ : Monotone ρ) (hγ : Continuous γ) (hor : direction = 1 ∨ direction = -1)
    (hnonneg : 0 ≤ r0) (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ qm qp : Growth, Continuous (Function.uncurry qm) ∧ Continuous (Function.uncurry qp) ∧
      (∀ s y, r0 ≤ qm s y ∧ qm s y ≤ ρ (direction * y - γ s) ∧
        ρ (direction * y - γ s) ≤ qp s y ∧ qp s y ≤ R) ∧
      ∀ s y, qp s y ≤ qm s (y + δ * direction) := by
  have hor_sq : direction * direction = 1 := by rcases hor with h | h <;> norm_num [h]
  have hi (a b : ℝ) : IntervalIntegrable ρ volume a b := by
    refine (intervalIntegrable_const (c := R)).mono_fun'
      hρ.measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    change ‖ρ y‖ ≤ R
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg.trans (hb y).1)]
    exact (hb y).2
  let primitive (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, ρ u
  have hprim : Continuous primitive := intervalIntegral.continuous_primitive hi 0
  let lower (y : ℝ) : ℝ := (primitive y - primitive (y - δ)) / δ
  have hlc : Continuous lower := (hprim.sub (hprim.comp (continuous_id.sub continuous_const))).div_const _
  have havg (y : ℝ) : lower y = (∫ u in (y - δ)..y, ρ u) / δ := by
    unfold lower primitive
    rw [intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 (y - δ))]
  have hmean (y l u : ℝ) (h : ∀ z ∈ Icc (y - δ) y, l ≤ ρ z ∧ ρ z ≤ u) :
      l ≤ lower y ∧ lower y ≤ u := by
    rw [havg]
    have hinterval : y - δ ≤ y := sub_le_self _ hδ.le
    have hlo := intervalIntegral.integral_mono_on hinterval intervalIntegrable_const
      (hi (y - δ) y) (fun z hz => (h z hz).1)
    have hhi := intervalIntegral.integral_mono_on hinterval (hi (y - δ) y)
      intervalIntegrable_const (fun z hz => (h z hz).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hlo hhi
    exact ⟨(le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hlo),
      (div_le_iff₀ hδ).mpr (by simpa [mul_comm] using hhi)⟩
  have hbounds (y : ℝ) :
      r0 ≤ lower y ∧ lower y ≤ ρ y ∧ ρ y ≤ lower (y + δ) ∧ lower (y + δ) ≤ R := by
    have hl := hmean y r0 (ρ y) fun z hz => ⟨(hb z).1, hρ hz.2⟩
    have hu := hmean (y + δ) (ρ y) R fun z hz =>
      ⟨hρ (by linarith only [hz.1]), (hb z).2⟩
    exact ⟨hl.1, hl.2, hu.1, hu.2⟩
  have hcoordinate : Continuous (fun p : ℝ × ℝ => direction * p.2 - γ p.1) :=
    (continuous_const.mul continuous_snd).sub (hγ.comp continuous_fst)
  refine ⟨fun s y => lower (direction * y - γ s),
    fun s y => lower (direction * y - γ s + δ), hlc.comp hcoordinate,
    hlc.comp (hcoordinate.add continuous_const), fun s y => hbounds _, fun s y => ?_⟩
  change lower (direction * y - γ s + δ) ≤ lower (direction * (y + δ * direction) - γ s)
  have heq : direction * (y + δ * direction) - γ s = direction * y - γ s + δ := by
    calc
      _ = direction * y - γ s + δ * (direction * direction) := by ring
      _ = _ := by rw [hor_sq, mul_one]
  rw [heq]

/-- The monotone profile and its continuous translation admit a spatial shift. -/
theorem moving_monotone_shiftable {ρ γ : ℝ → ℝ} {direction r0 R : ℝ}
    (hρ : Monotone ρ) (hγ : Continuous γ) (hor : direction = 1 ∨ direction = -1)
    (hpos : 0 < r0) (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) :
    GrowthShiftable (fun s y => ρ (direction * y - γ s)) r0 R := by
  have hor_abs : |direction| = 1 := by rcases hor with h | h <;> simp [h]
  refine ⟨fun _ => direction, fun _ => 0, 0, 1, le_rfl, one_pos,
    fun _ => hasDerivAt_const _ _, measurable_const, fun _ => hor_abs.le,
    fun _ => by norm_num, fun δ hδ _ => ?_⟩
  exact moving_monotone_envelopes hρ hγ hor hpos.le hb hδ

/-- The stopping formula holds with bounded positive monotone profiles whose spatial
interfaces follow a common continuous translation, with either orientation. -/
theorem moving_monotone_solution {ρ γ : ℝ → ℝ} {direction r0 R : ℝ}
    (hρ : Monotone ρ) (hγ : Continuous γ) (hor : direction = 1 ∨ direction = -1)
    (hpos : 0 < r0) (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) :
    Conclusion (fun s y => ρ (direction * y - γ s)) := by
  let r : Growth := fun s y => ρ (direction * y - γ s)
  have hr : Measurable (Function.uncurry r) :=
    hρ.measurable.comp ((measurable_const.mul measurable_snd).sub
      (hγ.measurable.comp measurable_fst))
  have hbr : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R := fun s y => hb _
  have hshift : GrowthShiftable r r0 R := moving_monotone_shiftable hρ hγ hor hpos hb
  exact conclusion_of_bounds r hr R
    (fun s _ y => by rw [abs_of_nonneg (hpos.le.trans (hbr s y).1)]; exact (hbr s y).2)
    (shiftable_growth_upper hr hpos hbr hshift)
    (shiftable_growth_lower hr hpos hbr hshift)

/-- Static monotone rates can have variable pieces and arbitrarily many jumps. -/
theorem monotone_spatial_solution {ρ : ℝ → ℝ} {r0 R : ℝ}
    (hρ : Monotone ρ) (hpos : 0 < r0) (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) :
    Conclusion (fun _ y => ρ y) := by
  simpa only [one_mul, sub_zero] using
    (moving_monotone_solution (γ := fun _ => 0) hρ continuous_const (Or.inl rfl) hpos hb)

/-- A single moving upward jump, with continuous interface and arbitrary bounded positive
constants on its two sides. -/
theorem moving_step_solution {γ : ℝ → ℝ} (hγ : Continuous γ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Conclusion (fun s y => if y < γ s then a else b) := by
  let profile (y : ℝ) : ℝ := if y < 0 then a else b
  have hmono : Monotone profile := by
    intro u v huv
    by_cases hv : v < 0
    · simp [profile, hv, huv.trans_lt hv]
    · by_cases hu : u < 0 <;> simp [profile, hu, hv, hab]
  have hb (y : ℝ) : a ≤ profile y ∧ profile y ≤ b := by
    by_cases h : y < 0 <;> simp [profile, h, hab]
  simpa only [profile, one_mul, sub_neg] using
    (moving_monotone_solution hmono hγ (Or.inl rfl) ha hb)

end Lip2105

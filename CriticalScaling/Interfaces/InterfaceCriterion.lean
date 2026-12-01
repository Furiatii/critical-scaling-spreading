import CriticalScaling.Interfaces.InterfaceMotion

/-! Geometric verification of the path comparison for continuous envelopes. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal

/-- To transfer the interval costs it suffices to compare the values of the
envelopes away from a finite collection of thin tubes. The trajectory is
moved by the Lipschitz field A and an offset chosen by averaging. -/
theorem transfers_of_interface_field_with_exceptions {ι : Type*} [Fintype ι]
    {A r lo hi : Growth} {r0 R t x E μ ξ M δ w b d : ℝ} {L : ℝ≥0}
    {γ : ι → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    {excluded : Set ℝ} (hex : MeasurableSet excluded) (hsubEx : excluded ⊆ Icc 0 t)
    (times : Finset ℝ) (ends₀ : 0 ∈ times) (endsₜ : t ∈ times)
    (hA : LipschitzWith L (Function.uncurry A)) (hM : 0 ≤ M)
    (hAb : ∀ s y, |A s y| ≤ M) (hδ : 0 < δ) (hw : 0 < w) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hξ : 0 < ξ) (hd : 0 ≤ d) (h0 : 0 ≤ r0)
    (hr : Measurable (Function.uncurry r))
    (hl : Measurable (Function.uncurry lo)) (hu : Measurable (Function.uncurry hi))
    (order : ∀ s y, r0 ≤ lo s y ∧ lo s y ≤ r s y ∧ r s y ≤ hi s y ∧ hi s y ≤ R)
    (localGrowth : ∀ s ∈ Icc 0 t, s ∉ excluded → (∀ u ∈ times, δ < |s - u|) →
      ∀ y : ℝ, (y - x)^2 ≤ 2 * E * t → ∀ a ∈ Ioo 0 w,
      (∀ j, b < |y + δ * A s y + a - γ j s|) →
      hi (t - s) y ≤ lo (t - s) (y + δ * A s y + a) + d)
    (budget : ξ * E + (1 + 1 / ξ) * (2 * (δ * (L : ℝ))^2 * (t + 2 * E) +
        (M + w / δ)^2 * ((times.card : ℝ) * (2 * δ))) +
        (t * d + ((times.card : ℝ) * (2 * δ) +
          ((Fintype.card ι : ℝ) * (2 * b) * t) / w + (volume excluded).toReal) * R) ≤ μ) :
    PathCostTransfer hi r t x E μ ∧ PathCostTransfer r lo t x E μ := by
  obtain ⟨_, generate⟩ := exists_ramped_path_avoiding_interfaces hγ times ends₀ endsₜ
    hA hM hAb hδ hw ht (E := E) (b := b)
  have R0 : 0 ≤ R := h0.trans (le_trans (order 0 0).1
    ((order 0 0).2.1.trans ((order 0 0).2.2.1.trans (order 0 0).2.2.2)))
  apply transfers_of_envelope_displacement ht h0 hξ hd hr hl hu order
    (B := 2 * (δ * (L : ℝ))^2 * (t + 2 * E) + (M + w / δ)^2 * ((times.card : ℝ) * (2 * δ)))
  intro f hf hE
  obtain ⟨a, ha, g, S, h0, h1, _, hs, hsub, hvol, henergy, good⟩ := generate f hE
  let ρ (s : ℝ) := t - s
  have hc : Measurable ρ := measurable_const.sub measurable_id
  let T := ρ ⁻¹' (S ∪ excluded)
  have hUnion : MeasurableSet (S ∪ excluded) := hs.union hex
  have hT : MeasurableSet T := hc hUnion
  have hv : volume T = volume (S ∪ excluded) := by
    have m : MeasurePreserving ρ volume volume := volume.measurePreserving_sub_left t
    rw [show volume T = Measure.map ρ volume (S ∪ excluded) from (Measure.map_apply hc hUnion).symm,
      m.map_eq]
  have hTsub : T ⊆ Icc 0 t := by
    intro s h
    have h' := union_subset hsub hsubEx h
    exact ⟨by linarith only [h'.2], by linarith only [h'.1]⟩
  have hW : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.mpr hw).ne'
  have hvolReal : (volume S).toReal ≤ (times.card : ℝ) * (2 * δ) +
        ((Fintype.card ι : ℝ) * (2 * b) * t) / w := by
    have finiteRamp : (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ≠ ⊤ := by finiteness
    have finiteStrip : ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2 * b) * ENNReal.ofReal t) /
        ENNReal.ofReal w ≠ ⊤ := by finiteness
    have finiteBoth := ENNReal.add_ne_top.mpr ⟨finiteRamp, finiteStrip⟩
    have h := ENNReal.toReal_mono finiteBoth hvol
    simpa only [ENNReal.toReal_add finiteRamp finiteStrip, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hb),
      ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hw.le] using h
  refine ⟨g, T, h0, h1, hT, hTsub, henergy, ?_, ?_⟩
  · rw [hv]
    have hsf := ((measure_mono (μ := volume) hsub).trans_lt measure_Icc_lt_top).ne
    have hef := ((measure_mono (μ := volume) hsubEx).trans_lt measure_Icc_lt_top).ne
    have hv' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsf, hef⟩)
      (measure_union_le (μ := volume) S excluded)
    rw [ENNReal.toReal_add hsf hef] at hv'
    have hvR := mul_le_mul_of_nonneg_right
      (hv'.trans (add_le_add_left hvolReal (volume excluded).toReal)) R0
    linarith only [budget, hvR]
  · intro s hst hsT
    have hnot : s ∉ S := by
      intro h
      apply hsT
      change t - (t - s) ∈ S ∪ excluded
      rw [sub_sub_cancel]
      exact Or.inl h
    have hex' : s ∉ excluded := by
      intro h
      apply hsT
      change t - (t - s) ∈ S ∪ excluded
      rw [sub_sub_cancel]
      exact Or.inr h
    obtain ⟨heq, hmargin, haway⟩ := good s hst hnot
    have hball := disp_sq f le_rfl hst.1
    rw [hf, energy_zero, sub_zero, sub_zero] at hball
    have hsE := (energy_mono f hst.1 hst.2).trans hE
    have hs0 := energy_mono f le_rfl hst.1
    rw [energy_zero] at hs0
    have hE0 := hs0.trans hsE
    have hcoord : (f.pos s - x)^2 ≤ 2 * E * t :=
      hball.trans (mul_le_mul (by linarith only [hsE]) hst.2 hst.1 (by positivity))
    rw [heq] at haway ⊢
    exact localGrowth s hst hex' hmargin (f.pos s) hcoord a ha haway

/-- To transfer the interval costs it suffices to compare the values of the
envelopes away from a finite collection of thin tubes. The trajectory is
moved by the Lipschitz field A and an offset chosen by averaging. -/
theorem transfers_of_interface_field {ι : Type*} [Fintype ι]
    {A r lo hi : Growth} {r0 R t x E μ ξ M δ w b d : ℝ} {L : ℝ≥0}
    {γ : ι → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    (times : Finset ℝ) (ends₀ : 0 ∈ times) (endsₜ : t ∈ times)
    (hA : LipschitzWith L (Function.uncurry A)) (hM : 0 ≤ M)
    (hAb : ∀ s y, |A s y| ≤ M) (hδ : 0 < δ) (hw : 0 < w) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hξ : 0 < ξ) (hd : 0 ≤ d) (h0 : 0 ≤ r0)
    (hr : Measurable (Function.uncurry r))
    (hl : Measurable (Function.uncurry lo)) (hu : Measurable (Function.uncurry hi))
    (order : ∀ s y, r0 ≤ lo s y ∧ lo s y ≤ r s y ∧ r s y ≤ hi s y ∧ hi s y ≤ R)
    (localGrowth : ∀ s ∈ Icc 0 t, (∀ u ∈ times, δ < |s - u|) →
      ∀ y : ℝ, (y - x)^2 ≤ 2 * E * t → ∀ a ∈ Ioo 0 w,
      (∀ j, b < |y + δ * A s y + a - γ j s|) →
      hi (t - s) y ≤ lo (t - s) (y + δ * A s y + a) + d)
    (budget : ξ * E + (1 + 1 / ξ) * (2 * (δ * (L : ℝ))^2 * (t + 2 * E) +
        (M + w / δ)^2 * ((times.card : ℝ) * (2 * δ))) +
        (t * d + ((times.card : ℝ) * (2 * δ) +
          ((Fintype.card ι : ℝ) * (2 * b) * t) / w) * R) ≤ μ) :
    PathCostTransfer hi r t x E μ ∧ PathCostTransfer r lo t x E μ := by
  apply transfers_of_interface_field_with_exceptions hγ
    (excluded := ∅) MeasurableSet.empty (empty_subset _) times ends₀ endsₜ
    hA hM hAb hδ hw hb ht hξ hd h0 hr hl hu order
  · exact fun s hs _ => localGrowth s hs
  · simpa using budget

end Lip2105

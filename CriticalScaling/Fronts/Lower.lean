import CriticalScaling.Continuous.Continuous

/-! The pointwise profile provides a lower bound for the rightmost particle. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

/-- Any threshold strictly to the left of a point with finite limiting
log-density is exceeded by a particle with probability tending to one. -/
theorem front_left_of_finite_profile (r : Growth) (hr : Measurable (Function.uncurry r))
    (hc : ContinuousRate r) {κ t x y η : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hxy : x < y)
    (hy : cutoffValue r κ t y ≠ ⊤) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop,
        let ε := κ / Real.log (K : ℝ)
        tapeLaw r ν ε d h {ω | ∀ j ∈ population K ω ⌊t / (ε * d)⌋₊,
          ε * h * (j : ℝ) ≤ x} < ENNReal.ofReal η := by
  have hU : Iio (⊤ : EReal) ∈ 𝓝 (cutoffValue r κ t y) :=
    Iio_mem_nhds (lt_top_iff_ne_top.mpr hy)
  obtain ⟨δ, hδ, hlim⟩ := (continuous_solution r hr hc κ hκ t ht y).2 _ hU η hη
  refine ⟨δ, hδ, ?_⟩
  intro d h hd hdδ hh hhδ ν hν
  obtain ⟨K₀, hK₀⟩ := hlim d h hd hdδ hh hhδ ν hν
  filter_upwards [eventually_ge_atTop (max 2 K₀),
    (eps_tendsto hκ).eventually (ev_le (div_pos (sub_pos.mpr hxy) hh))] with K hK hε
  dsimp only
  let ε := κ / Real.log (K : ℝ)
  let n := ⌊t / (ε * d)⌋₊
  let i := ⌊y / (ε * h)⌋
  have hεh : 0 < ε * h := mul_pos hε.1 hh
  have hgap : ε * h ≤ y - x := (le_div_iff₀ hh).mp hε.2
  have hloc : x < ε * h * (i : ℝ) := by
    have hfloor := Int.sub_one_lt_floor (y / (ε * h))
    have hmul := mul_lt_mul_of_pos_left hfloor hεh
    have he : ε ≠ 0 := hε.1.ne'
    have hid : ε * h * (y / (ε * h) - 1) = y - ε * h := by
      field_simp [he, hh.ne']
      <;> ring
    rw [hid] at hmul
    exact (le_sub_comm.mp hgap).trans_lt hmul
  have hsub : {ω | ∀ j ∈ population K ω n, ε * h * (j : ℝ) ≤ x} ⊆
      {ω | logDensity κ d h t y K ω ∉ Iio (⊤ : EReal)} := by
    intro ω hω
    have hz : (population K ω n).count i = 0 :=
      List.count_eq_zero.mpr (fun hmem => hloc.not_ge (hω i hmem))
    change (if (population K ω n).count i = 0 then ⊤ else _) ∉ Iio (⊤ : EReal)
    simp [hz]
  exact (measure_mono hsub).trans_lt (hK₀ K hK)

end

end Lip2105

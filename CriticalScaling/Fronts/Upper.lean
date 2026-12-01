import CriticalScaling.Continuous.Continuous
import CriticalScaling.Fronts.Energy
import CriticalScaling.Fronts.Margin

/-! Simultaneous exclusion at all spatial points with infinite limiting profile. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

/-- The microscopic process leaves the entire infinite-value region empty
with probability tending to one in the iterated critical limit. -/
theorem infinite_profile_simultaneously_vacant (r : Growth)
    (hr : Measurable (Function.uncurry r)) (cr : ContinuousRate r)
    {κ t η : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        let ε := κ / Real.log (K : ℝ)
        tapeLaw r ν ε dt dx
          {ω | ∃ j ∈ population K ω ⌊t / (ε * dt)⌋₊,
            cutoffValue r κ t (ε * dx * (j : ℝ)) = ⊤} < ENNReal.ofReal η := by
  obtain ⟨hcont, r0, R, hr0, hbounds⟩ := cr
  have hR0 : 0 < R := (hr0.trans_le (hbounds 0 le_rfl 0).1).trans_le (hbounds 0 le_rfl 0).2
  have hr0R : r0 ≤ R := (hbounds 0 le_rfl 0).1.trans (hbounds 0 le_rfl 0).2
  have hnneg (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : 0 ≤ r s y ∧ r s y ≤ R :=
    ⟨hr0.le.trans (hbounds s hs y).1, (hbounds s hs y).2⟩
  have habs (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |r s y| ≤ R := by
    rw [abs_of_nonneg (hnneg s hs y).1]
    exact (hnneg s hs y).2
  let E := 2 * (κ + t * R)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨ℓ, hℓ, margin⟩ :=
    no_weak_path_at_infinite_profile r hr hκ ht hR0.le hE hnneg
  let B := 2 * t * (κ + t * R)
  let x := B + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htop : cutoffValue r κ t x = ⊤ := by
    by_contra hx
    have hv : x ^ 2 < B := finite_profile_displacement r hr ht habs hx
    have hsq := sq_nonneg B
    dsimp [x] at hv
    nlinarith only [hv, hsq, hB]
  let region : Set ℝ := {y | cutoffValue r κ t y = ⊤}
  obtain ⟨δ, hδ, core⟩ := upper_core_with_region κ hκ t ht x (κ + 1) (κ + 2) region
    (by linarith) r0 R hr0 hr0R ℓ hℓ η hη
  refine ⟨δ, hδ, fun dt dx hd hdδ hdx hdxδ ν hν => ?_⟩
  refine (core r hr hcont hbounds dt dx hd hdδ hdx hdxδ r
    (fun s hs y => ⟨(hbounds s hs y).1, le_rfl⟩) ν hν ?_).mono ?_
  · intro f hf hft hfE e heκ heℓ _ hweak _
    have hftop : cutoffValue r κ t (f.pos 0) = ⊤ := by
      rcases hf with heq | hmem
      · rwa [heq]
      · exact hmem
    have hnonneg : 0 ≤ min (dt * r0 ^ 2 / 64) (1 / 4) :=
      le_min (by positivity) (by norm_num)
    have hp := mul_nonneg hnonneg hℓ.le
    exact margin f hft hfE hftop e _ hnonneg (by linarith only [heκ, hκ])
      (by linarith only [heℓ, hp]) hweak
  · intro K hK
    exact hK.2 le_rfl

end Lip2105

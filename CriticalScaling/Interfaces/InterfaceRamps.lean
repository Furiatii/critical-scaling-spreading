import CriticalScaling.Interfaces.InterfaceDirections
import CriticalScaling.Interfaces.InterfaceAvoidance
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A single ramp for an arbitrary finite partition of the time axis. -/

namespace Lip2105

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- The ramp vanishes at all partition times. Its variation is confined to
closed intervals of radius δ around those times, with total length at most
2δ times the number of partition times. -/
theorem exists_partition_ramp (times : Finset ℝ) (ht : times.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ramp : ℝ → ℝ) (S : Set ℝ),
      MeasurableSet S ∧ volume S ≤ (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ∧
      LipschitzWith (Real.toNNReal (1 / δ)) ramp ∧
      (∀ s, 0 ≤ ramp s ∧ ramp s ≤ 1) ∧ (∀ s ∈ times, ramp s = 0) ∧
      ∀ s ∉ S, ramp s = 1 ∧ HasDerivAt ramp 0 s ∧
        ∀ a ∈ times, δ < |s - a| := by
  classical
  let T : Set ℝ := times
  let S : Set ℝ := ⋃ a ∈ times, Icc (a - δ) (a + δ)
  let D (s : ℝ) := Metric.infDist s T
  let ramp (s : ℝ) := min 1 (D s / δ)
  have hc : IsCompact T := times.finite_toSet.isCompact
  have nonempty : T.Nonempty := ht
  have Dlip : LipschitzWith 1 D := Metric.lipschitz_infDist_pt T
  have Dpos (s : ℝ) : 0 ≤ D s := Metric.infDist_nonneg
  have outside (s : ℝ) (hs : s ∉ S) : δ < D s := by
    obtain ⟨a, ha, heq⟩ := hc.exists_infDist_eq_dist nonempty s
    rw [show D s = dist s a from heq, Real.dist_eq]
    apply lt_of_not_ge
    intro h
    have habs := abs_le.mp h
    exact hs (mem_iUnion₂.mpr ⟨a, ha, by
      exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩⟩)
  have hscale : LipschitzWith (Real.toNNReal (1 / δ)) fun s => D s / δ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := Dlip.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), ← sub_div, abs_div, abs_of_pos hδ,
      one_div_mul_eq_div, Real.dist_eq]
    exact div_le_div_of_nonneg_right h hδ.le
  refine ⟨ramp, S, times.measurableSet_biUnion (fun _ _ => measurableSet_Icc), ?_,
    hscale.const_min 1, ?_, ?_, ?_⟩
  · calc
      volume S ≤ ∑ a ∈ times, volume (Icc (a - δ) (a + δ)) :=
        measure_biUnion_finset_le _ _
      _ = (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
        simp only [Real.volume_Icc, show ∀ a : ℝ, a + δ - (a - δ) = 2 * δ from fun _ => by ring,
          Finset.sum_const, nsmul_eq_mul]
  · intro s
    exact ⟨le_min zero_le_one (div_nonneg (Dpos s) hδ.le), min_le_left _ _⟩
  · intro s hs
    have heq : D s = 0 := Metric.infDist_zero_of_mem (show s ∈ T from hs)
    simp [ramp, heq]
  · intro s hs
    have one (x : ℝ) (hx : δ < D x) : ramp x = 1 :=
      min_eq_left ((le_div_iff₀ hδ).mpr (by simpa using hx.le))
    refine ⟨one s (outside s hs), (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_, ?_⟩
    · have hnear : {x : ℝ | δ < D x} ∈ 𝓝 s :=
        (isOpen_lt continuous_const Dlip.continuous).mem_nhds (outside s hs)
      filter_upwards [hnear] with x hx
      exact one x hx
    · intro a ha
      have h := Metric.infDist_le_dist_of_mem (x := s) (show a ∈ T from ha)
      rw [Real.dist_eq] at h
      exact (outside s hs).trans_le h

end Lip2105

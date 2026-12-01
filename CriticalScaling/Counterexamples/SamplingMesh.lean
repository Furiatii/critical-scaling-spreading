import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Deterministic lemmas for the sampling counterexample. -/

namespace Arxiv2105Sampling

open MeasureTheory Set

theorem intervalIntegral_eq_of_countable_times {times : Set ℝ}
    (htimes : times.Countable) {g₁ g₂ : ℝ → ℝ}
    (heq : ∀ s ∉ times, g₁ s = g₂ s) (a b : ℝ) :
    (∫ s in a..b, g₁ s) = ∫ s in a..b, g₂ s := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [htimes.ae_notMem (volume : Measure ℝ)] with s hs _
  exact heq s hs

theorem exists_avoiding_step {times : Set ℝ} (htimes : times.Countable)
    (scale : ℕ → ℝ) (hscale : ∀ k, 0 < scale k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ∈ Ioo 0 δ, ∀ (k j : ℕ), 0 < j → scale k * (j : ℝ) * d ∉ times := by
  let excluded : Set ℝ := ⋃ k : ℕ, ⋃ j : ℕ,
    (fun s => s / (scale k * (j : ℝ))) '' times
  have hcountable : excluded.Countable :=
    countable_iUnion fun k => countable_iUnion fun j => htimes.image _
  have hnotSubset : ¬ Ioo (0 : ℝ) δ ⊆ excluded := by
    intro hsub
    have hzero : volume (Ioo (0 : ℝ) δ) = 0 :=
      measure_mono_null hsub (hcountable.measure_zero volume)
    rw [Real.volume_Ioo, sub_zero] at hzero
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) hzero
  obtain ⟨d, hd, hdExcluded⟩ := not_subset.mp hnotSubset
  refine ⟨d, hd, fun k j hj hs => hdExcluded ?_⟩
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, ?_⟩⟩
  have hden : scale k * (j : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos (hscale k) (Nat.cast_pos.mpr hj))
  exact ⟨scale k * (j : ℝ) * d, hs,
    (div_eq_iff hden).mpr (mul_comm _ _)⟩

/-- Every backwards path from 3 to 0 has action at least 7/2 over one unit of time
when the growth along the path is 1 outside a countable set of times. -/
theorem unit_action_lower_bound {times : Set ℝ} (htimes : times.Countable)
    {v growth : ℝ → ℝ} (hgrowth : ∀ s ∉ times, growth s = 1)
    (hv : IntervalIntegrable v volume 0 1)
    (hv_sq : IntervalIntegrable (fun s => (v s)^2) volume 0 1)
    (hdisplacement : (∫ s in (0 : ℝ)..1, v s) = -3) :
    (7 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..1, (v s)^2 / 2 - growth s := by
  rw [intervalIntegral_eq_of_countable_times htimes
    (g₂ := fun s => (v s)^2 / 2 - 1) (fun s hs => by rw [hgrowth s hs]) 0 1]
  have linear_integrable : IntervalIntegrable (fun s => 3 * v s) volume 0 1 :=
    hv.const_mul _
  have kinetic_integrable : IntervalIntegrable (fun s => (v s)^2 / 2) volume 0 1 :=
    hv_sq.div_const _
  have nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (v s)^2 / 2 + 3 * v s + 9 / 2 := by
    apply intervalIntegral.integral_nonneg_of_forall zero_le_one
    intro s
    nlinarith [sq_nonneg (v s + 3)]
  rw [intervalIntegral.integral_add (kinetic_integrable.add linear_integrable)
      intervalIntegrable_const,
    intervalIntegral.integral_add kinetic_integrable linear_integrable,
    intervalIntegral.integral_const_mul, hdisplacement, intervalIntegral.integral_const]
    at nonneg
  rw [intervalIntegral.integral_sub kinetic_integrable intervalIntegrable_const,
    intervalIntegral.integral_const]
  norm_num at nonneg ⊢
  linarith

end Arxiv2105Sampling

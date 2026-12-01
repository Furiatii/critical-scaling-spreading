import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! A small translation avoids a finite family of moving interfaces for most times. -/

namespace Lip2105

open MeasureTheory Set Filter
open scoped ENNReal

/-- Among translations in an interval of length w, one spends at most the
average amount of time in the union of the tubes of half-width b. -/
theorem exists_offset_avoiding_interfaces {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ} {γ : ι → ℝ → ℝ}
    (hf : Measurable f) (hγ : ∀ j, Measurable (γ j)) {w b : ℝ} (hw : 0 < w) :
    ∃ a ∈ Ioo 0 w,
      μ {s | ∃ j, |f s + a - γ j s| ≤ b} ≤
        ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2 * b) * μ univ) /
          ENNReal.ofReal w := by
  classical
  let ν : Measure ℝ := volume.restrict (Ioo 0 w)
  have hν : ν univ = ENNReal.ofReal w := by
    simp [ν, Real.volume_Ioo]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hνne : ν ≠ 0 := Measure.measure_univ_ne_zero.mp (by
    rw [hν]
    exact (ENNReal.ofReal_pos.mpr hw).ne')
  let bad : Set (ℝ × ℝ) := ⋃ j : ι, {p | |f p.1 + p.2 - γ j p.1| ≤ b}
  have hbad : MeasurableSet bad := MeasurableSet.iUnion fun j =>
    measurableSet_le (continuous_abs.measurable.comp
      (((hf.comp measurable_fst).add measurable_snd).sub ((hγ j).comp measurable_fst)))
      measurable_const
  have hsingle (s : ℝ) (j : ι) : ν {a | |f s + a - γ j s| ≤ b} ≤ ENNReal.ofReal (2*b) := by
    have heq : {a | |f s + a - γ j s| ≤ b} =
        Icc (γ j s - f s - b) (γ j s - f s + b) := by
      ext a
      change |f s + a - γ j s| ≤ b ↔ γ j s - f s - b ≤ a ∧ a ≤ γ j s - f s + b
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [heq]
    refine ((Measure.restrict_le_self (μ := volume)) _).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  have hsection (s : ℝ) :
      ν (Prod.mk s ⁻¹' bad) ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2*b) := by
    have heq : Prod.mk s ⁻¹' bad = ⋃ j : ι, {a | |f s + a - γ j s| ≤ b} := by
      ext a
      simp [bad]
    rw [heq]
    refine (measure_iUnion_le _).trans ?_
    simp only [tsum_fintype]
    calc
      (∑ j : ι, ν {a | |f s + a - γ j s| ≤ b}) ≤ ∑ _ : ι, ENNReal.ofReal (2*b) :=
        Finset.sum_le_sum fun j _ => hsingle s j
      _ = _ := by simp [nsmul_eq_mul]
  have hprod : (μ.prod ν) bad ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2*b) * μ univ := by
    rw [Measure.prod_apply hbad]
    refine (lintegral_mono hsection).trans_eq ?_
    exact lintegral_const _
  have hnull : ν (Ioo (0 : ℝ) w)ᶜ = 0 := by
    change volume.restrict (Ioo (0 : ℝ) w) (Ioo (0 : ℝ) w)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
  obtain ⟨a, ha, hmean⟩ := exists_notMem_null_le_laverage hνne
    (measurable_measure_prodMk_right (μ := μ) hbad).aemeasurable hnull
  refine ⟨a, by simpa using ha, ?_⟩
  have heq : (fun s => (s, a)) ⁻¹' bad = {s | ∃ j, |f s + a - γ j s| ≤ b} := by
    ext s
    simp [bad]
  rw [laverage_eq, ← Measure.prod_apply_symm hbad, hν, heq] at hmean
  exact hmean.trans (ENNReal.div_le_div_right hprod _)

end Lip2105

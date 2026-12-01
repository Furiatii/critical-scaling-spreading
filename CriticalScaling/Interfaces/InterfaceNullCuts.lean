import CriticalScaling.Interfaces.InterfaceStability
import CriticalScaling.Interfaces.InterfaceDirections
import CriticalScaling.Interfaces.InterfaceSlabs
import Mathlib.MeasureTheory.Measure.Regular

/-! Compact null sets of exceptional times can be removed using finite
interval covers, with an arbitrarily small continuous weight. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped ENNReal

/-- A geometric result available after cutting out every finite interval
cover of a compact null set extends across that set. The cut rate may
be changed arbitrarily outside the observation window. -/
theorem path_sandwich_of_compact_null_cuts {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (h0 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (N : ℝ → Set ℝ)
    (hN : ∀ t > (0 : ℝ), IsCompact (N t) ∧ volume (N t) = 0 ∧ 0 ∈ N t ∧ t ∈ N t)
    (cut : ∀ t > (0 : ℝ), ∀ (ι : Type) (F : Finset ι) (a b : ι → ℝ),
      N t ⊆ ⋃ i ∈ F, Ioo (a i) (b i) →
      ∃ q : Growth, Measurable (Function.uncurry q) ∧ GrowthPathSandwich q r0 R ∧
        (∀ s y, r0 ≤ q s y ∧ q s y ≤ R) ∧
        (∀ s ∈ Icc 0 t, s ∉ ⋃ i ∈ F, Ioo (a i) (b i) → ∀ y, q s y = r s y)) :
    GrowthPathSandwich r r0 R := by
  classical
  apply path_sandwich_of_time_approx hr h0 rb
  intro t ε ht hε
  obtain ⟨hK, hnull, hN0, hNt⟩ := hN t ht
  let B := R - r0
  have B0 : 0 ≤ B := sub_nonneg.mpr ((rb 0 0).1.trans (rb 0 0).2)
  let budget := ε / (B + 1)
  have hb : 0 < budget := by dsimp [budget]; positivity
  have hvol : volume (N t) < ENNReal.ofReal budget := by
    rw [hnull]
    exact ENNReal.ofReal_pos.mpr hb
  obtain ⟨V, hNV, hV, hvolV⟩ := (N t).exists_isOpen_lt_of_lt _ hvol
  have small_closed (z : N t) : ∃ d > 0, Metric.closedBall z.val d ⊆ V := by
    obtain ⟨a, ha, hsub⟩ := Metric.isOpen_iff.mp hV z.val (hNV z.property)
    exact ⟨a/2, by positivity, (Metric.closedBall_subset_ball (by linarith only [ha])).trans hsub⟩
  choose d hd hVball using small_closed
  have cover : N t ⊆ ⋃ z : N t, Metric.ball z.val (d z) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hd _)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cover
  let a (z : N t) := z.val - d z
  let b (z : N t) := z.val + d z
  have hCut : N t ⊆ ⋃ i ∈ F, Ioo (a i) (b i) := by
    simpa only [Real.ball_eq_Ioo] using hF
  obtain ⟨q, hq, hqs, qb, eqOff⟩ := cut t ht (N t) F a b hCut
  let C := ⋃ i ∈ F, Metric.closedBall i.val (d i)
  have hC : IsClosed C := isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  have hCV : C ⊆ V := by
    intro s hs
    obtain ⟨z, _, hz⟩ := mem_iUnion₂.mp hs
    exact hVball z hz
  let P := Icc (0 : ℝ) t \ V
  let D := C ∪ (Ioo 0 t)ᶜ
  have hP : IsCompact P := isCompact_Icc.diff hV
  have hD : IsClosed D := hC.union isOpen_Ioo.isClosed_compl
  have disj : Disjoint P D := by
    apply Set.disjoint_left.mpr
    intro s hs hDs
    rcases hDs with hC | hOutside
    · exact hs.2 (hCV hC)
    · have h0 := hs.1.1.lt_of_ne (fun h => hs.2 (h.symm ▸ hNV hN0))
      have ht' := hs.1.2.lt_of_ne (fun h => hs.2 (h ▸ hNV hNt))
      exact hOutside ⟨h0, ht'⟩
  obtain ⟨σ, L, hσ, hσB, hPos, hNeg⟩ := exists_lipschitz_trace_direction hP hD disj
  let w (s : ℝ) := B * (1 - σ s) / 2
  have hw : Continuous w := (continuous_const.mul (continuous_const.sub hσ.continuous)).div_const _
  have wB (s : ℝ) : 0 ≤ w s ∧ w s ≤ B := by
    dsimp [w]
    constructor
    · exact div_nonneg (mul_nonneg B0 (sub_nonneg.mpr (hσB s).2)) (by norm_num)
    · have h := mul_le_mul_of_nonneg_left
        (show 1 - σ s ≤ 2 by linarith only [(hσB s).1]) B0
      linarith only [h]
  have w_D {s : ℝ} (hs : s ∈ D) : w s = B := by
    rw [show w s = B * (1 - σ s) / 2 from rfl, hNeg s hs]
    ring
  have w_P {s : ℝ} (hs : s ∈ P) : w s = 0 := by
    simp [w, hPos s hs]
  refine ⟨q, w, hq, hqs, hw, ?_, ?_⟩
  · intro s y
    have bound : |r s y - q s y| ≤ B := by
      rw [abs_le]
      dsimp [B]
      exact ⟨by linarith only [(rb s y).1, (qb s y).2],
        by linarith only [(rb s y).2, (qb s y).1]⟩
    by_cases h : s ∈ Icc 0 t
    · by_cases hU : s ∈ ⋃ i ∈ F, Ioo (a i) (b i)
      · have hsC : s ∈ C := by
          obtain ⟨z, hzF, hz⟩ := mem_iUnion₂.mp hU
          apply mem_iUnion₂.mpr
          refine ⟨z, hzF, Metric.ball_subset_closedBall ?_⟩
          simpa only [Real.ball_eq_Ioo] using hz
        rw [w_D (Or.inl hsC)]
        exact bound
      · rw [eqOff s h hU y, sub_self, abs_zero]
        exact (wB s).1
    · rw [w_D (Or.inr (fun h' => h (Ioo_subset_Icc_self h')))]
      exact bound
  · have hfin : volume V < ⊤ := hvolV.trans ENNReal.ofReal_lt_top
    have vi : Integrable (V.indicator (fun _ : ℝ => B)) volume :=
      (integrable_indicator_iff hV.measurableSet).mpr (integrableOn_const hfin.ne)
    have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) : w s ≤ V.indicator (fun _ : ℝ => B) s := by
      by_cases h : s ∈ V
      · rw [indicator_of_mem h]; exact (wB s).2
      · rw [indicator_of_notMem h, w_P ⟨hs,h⟩]
    have hmon := intervalIntegral.integral_mono_on ht.le (hw.intervalIntegrable 0 t)
      vi.intervalIntegrable hpoint
    have hfull : (∫ s in (0 : ℝ)..t, V.indicator (fun _ => B) s) ≤ (volume V).toReal * B := by
      rw [intervalIntegral.integral_of_le ht.le]
      calc
        _ ≤ ∫ s : ℝ, V.indicator (fun _ => B) s :=
          setIntegral_le_integral vi (Filter.Eventually.of_forall fun s =>
            indicator_nonneg (fun _ _ => B0) s)
        _ = _ := by rw [integral_indicator_const _ hV.measurableSet, measureReal_def, smul_eq_mul]
    have hVB : (volume V).toReal ≤ budget := by
      have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolV.le
      simpa only [ENNReal.toReal_ofReal hb.le] using hv
    have hBE : budget * B ≤ ε := by
      have hh : budget * (B + 1) = ε := by dsimp [budget]; field_simp
      linarith only [hh,hb]
    exact hmon.trans (hfull.trans ((mul_le_mul_of_nonneg_right hVB B0).trans hBE))

/-- A compact null collection of collision or partition times is admissible
whenever each finite cover can be cut out to obtain separated time slabs. -/
theorem compact_null_cut_interfaces_solution {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (h0 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (N : ℝ → Set ℝ)
    (hN : ∀ t > (0 : ℝ), IsCompact (N t) ∧ volume (N t) = 0 ∧ 0 ∈ N t ∧ t ∈ N t)
    (cut : ∀ t > (0 : ℝ), ∀ (ι : Type) (F : Finset ι) (a b : ι → ℝ),
      N t ⊆ ⋃ i ∈ F, Ioo (a i) (b i) →
      ∃ q : Growth, Measurable (Function.uncurry q) ∧ HasSeparatedTimeSlabs q ∧
        (∀ s y, r0 ≤ q s y ∧ q s y ≤ R) ∧
        (∀ s ∈ Icc 0 t, s ∉ ⋃ i ∈ F, Ioo (a i) (b i) → ∀ y, q s y = r s y)) :
    Conclusion r := by
  apply path_sandwich_solution hr h0 rb
  apply path_sandwich_of_compact_null_cuts hr h0 rb N hN
  intro t ht ι F a b hcover
  obtain ⟨q, hq, atlas, qb, heq⟩ := cut t ht ι F a b hcover
  exact ⟨q, hq, path_sandwich_of_separated_time_slabs hq h0 qb atlas, qb, heq⟩

end Lip2105

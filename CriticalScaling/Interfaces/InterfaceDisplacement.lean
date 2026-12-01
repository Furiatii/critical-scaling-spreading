import CriticalScaling.Interfaces.InterfacePaths
import CriticalScaling.Interfaces.InterfaceRamps
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Kinetic energy of a bounded, Lipschitz space-time displacement with a time ramp. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped NNReal Topology

private lemma ac_along_path {A : Growth} {L : ℝ≥0}
    (hA : LipschitzWith L (Function.uncurry A)) (f : Path) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (fun s => A s (f.pos s)) 0 t := by
  let F (s : ℝ) := f.pos 0 + ∫ u in (0 : ℝ)..s, f.velocity u
  have F_ac : AbsolutelyContinuousOnInterval F 0 t :=
    ((LipschitzWith.const (f.pos 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((velocity_integrable f ht).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have f_ac : AbsolutelyContinuousOnInterval f.pos 0 t := by
    rw [absolutelyContinuousOnInterval_iff] at F_ac ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := F_ac ε hε
    refine ⟨δ, hδ, fun E hE hl => ?_⟩
    have heq : (∑ i ∈ Finset.range E.1, dist (f.pos (E.2 i).1) (f.pos (E.2 i).2)) =
        ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm := hE.1 i hi
      rw [uIcc_of_le ht] at hm
      exact congrArg₂ dist (f.primitive _ hm.1.1) (f.primitive _ hm.2.1)
    rw [heq]
    exact h E hE hl
  rw [absolutelyContinuousOnInterval_iff] at f_ac ⊢
  intro ε hε
  have c : 0 < ε / (2 * ((L : ℝ) + 1)) := by positivity
  obtain ⟨δ, hδ, hr⟩ := f_ac (ε / (2 * ((L : ℝ) + 1))) c
  refine ⟨min δ (ε / (2 * ((L : ℝ) + 1))), lt_min hδ c, fun E hE he => ?_⟩
  have h1 := hr E hE (he.trans_le (min_le_left _ _))
  have h2 := he.trans_le (min_le_right _ _)
  have hsum : ∑ i ∈ Finset.range E.1, dist (A (E.2 i).1 (f.pos (E.2 i).1))
      (A (E.2 i).2 (f.pos (E.2 i).2)) ≤
        (L : ℝ) * ((∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) +
        ∑ i ∈ Finset.range E.1, dist (f.pos (E.2 i).1) (f.pos (E.2 i).2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hA.dist_le_mul ((E.2 i).1, f.pos (E.2 i).1) ((E.2 i).2, f.pos (E.2 i).2)
    exact h.trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)) L.coe_nonneg)
  let sumDist := (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) +
    ∑ i ∈ Finset.range E.1, dist (f.pos (E.2 i).1) (f.pos (E.2 i).2)
  have hnonneg : 0 ≤ sumDist := by dsimp [sumDist]; positivity
  have hs : sumDist < ε / (2 * ((L : ℝ) + 1)) + ε / (2 * ((L : ℝ) + 1)) :=
    add_lt_add h2 h1
  have eq : ((L : ℝ) + 1) * (ε / (2 * ((L : ℝ) + 1)) + ε / (2 * ((L : ℝ) + 1))) = ε := by
    field_simp
    norm_num
  have hlt := mul_lt_mul_of_pos_left hs (show 0 < (L : ℝ) + 1 by positivity)
  rw [eq] at hlt
  exact hsum.trans_lt ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    hnonneg).trans_lt hlt)

private lemma path_ae_derivative (f : Path) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt f.pos (f.velocity s) s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(velocity_integrable f ht).ae_hasDerivAt_integral, Measure.ae_ne volume (0 : ℝ)]
    with s hs hne hmem
  have hs' : s ∈ uIcc (0 : ℝ) t := by simpa only [uIcc_of_le ht] using hmem
  refine ((hs hs' 0 left_mem_uIcc).const_add (f.pos 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm hne))] with u hu
  exact f.primitive u (show 0 < u from hu).le

private lemma derivative_along_path {A : Growth} {L : ℝ≥0}
    (hA : LipschitzWith L (Function.uncurry A)) {f : Path} {s : ℝ}
    (hf : HasDerivAt f.pos (f.velocity s) s) (hU : DifferentiableAt ℝ (fun u => A u (f.pos u)) s) :
    |deriv (fun u => A u (f.pos u)) s| ≤ (L : ℝ) * (1 + |f.velocity s|) := by
  let U (u : ℝ) := A u (f.pos u)
  have hlhs := (hU.hasDerivAt.tendsto_slope).abs
  have hrhs : Tendsto (fun x => (L : ℝ) * (1 + |_root_.slope f.pos s x|)) (𝓝[≠] s)
      (𝓝 ((L : ℝ) * (1 + |f.velocity s|))) :=
    (tendsto_const_nhds.add (hf.tendsto_slope.abs)).const_mul (L : ℝ)
  apply le_of_tendsto_of_tendsto hlhs hrhs
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hd : 0 < |u - s| := abs_pos.mpr (sub_ne_zero.mpr hu)
  change |_root_.slope U s u| ≤ (L : ℝ) * (1 + |_root_.slope f.pos s u|)
  rw [slope_def_field, slope_def_field, abs_div, abs_div, div_le_iff₀ hd]
  have h := hA.dist_le_mul (u, f.pos u) (s, f.pos s)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
  calc
    |U u - U s| ≤ (L : ℝ) * (|u - s| + |f.pos u - f.pos s|) :=
      h.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
        L.coe_nonneg)
    _ = (L : ℝ) * (1 + |f.pos u - f.pos s| / |u - s|) * |u - s| := by
      field_simp [hd.ne']

/-- A ramp that is flat outside a small measurable set gives an explicit
local L² bound for the change in velocity of a space-time displacement. -/
theorem exists_ramped_path {A : Growth} {ramp : ℝ → ℝ} {L : ℝ≥0} {M δ t E : ℝ}
    {S : Set ℝ} (hA : LipschitzWith L (Function.uncurry A))
    (hM : 0 ≤ M) (hAb : ∀ s y, |A s y| ≤ M)
    (hδ : 0 < δ) (ht : 0 ≤ t) (hS : MeasurableSet S)
    (hlip : LipschitzWith (Real.toNNReal (1 / δ)) ramp)
    (hb : ∀ s, 0 ≤ ramp s ∧ ramp s ≤ 1)
    (hflat : ∀ s ∉ S, HasDerivAt ramp 0 s) (f : Path) (hE : energy f t ≤ E) :
    ∃ g : Path,
      (∀ s, g.pos s = f.pos s + δ * ramp s * A s (f.pos s)) ∧
      (∫ s in (0 : ℝ)..t, (g.velocity s - f.velocity s)^2 / 2) ≤
        2 * (δ * (L : ℝ))^2 * (t + 2 * E) + M^2 * (volume (S ∩ Icc 0 t)).toReal := by
  let U (s : ℝ) := A s (f.pos s)
  let diff (s : ℝ) := δ * (deriv ramp s * U s + ramp s * deriv U s)
  let W (s : ℝ) := f.pos s + δ * (ramp s * U s)
  let v (s : ℝ) := f.velocity s + diff s
  have Uac (T : ℝ) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval U 0 T :=
    ac_along_path hA f hT
  have ae_U (T : ℝ) (hT : 0 ≤ T) :
      ∀ᵐ s ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ U s := by
    rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hT]
    exact (Uac T hT).ae_differentiableAt
  have ae_ramp (T : ℝ) (hT : 0 ≤ T) :
      ∀ᵐ s ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ ramp s := by
    rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hT]
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval.ae_differentiableAt
  have diff_bound (T : ℝ) (hT : 0 ≤ T) :
      ∀ᵐ s ∂volume.restrict (Icc 0 T),
        |diff s| ≤ δ * L * (1 + |f.velocity s|) + S.indicator (fun _ => M) s := by
    filter_upwards [path_ae_derivative f hT, ae_U T hT] with s hsf hsu
    have hbU : |deriv U s| ≤ (L : ℝ) * (1 + |f.velocity s|) :=
      derivative_along_path hA hsf hsu
    have hbD : |deriv ramp s| ≤ 1 / δ := by
      have h := norm_deriv_le_of_lipschitz (x₀ := s) hlip
      simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / δ)] using h
    have hmain : δ * (|ramp s| * |deriv U s|) ≤ δ * L * (1 + |f.velocity s|) := by
      rw [abs_of_nonneg (hb s).1, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (hb s).2).trans hbU) hδ.le
    have hextra : δ * (|deriv ramp s| * |U s|) ≤ S.indicator (fun _ => M) s := by
      by_cases h : s ∈ S
      · rw [indicator_of_mem h]
        calc
          _ ≤ δ * ((1 / δ) * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hbD (hAb s _) (abs_nonneg _) (by positivity)) hδ.le
          _ = M := by field_simp
      · rw [indicator_of_notMem h, (hflat s h).deriv]
        simp
    dsimp [diff]
    rw [abs_mul, abs_of_pos hδ]
    calc
      _ ≤ δ * (|deriv ramp s * U s| + |ramp s * deriv U s|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hδ.le
      _ ≤ _ := by rw [abs_mul, abs_mul, mul_add]; linarith only [hmain, hextra]
  have diffLp (T : ℝ) (hT : 0 ≤ T) : MemLp diff 2 (volume.restrict (Icc 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have B : MemLp (fun s => δ * L * (1 + |f.velocity s|) + M) 2
        (volume.restrict (Icc 0 T)) :=
      (((memLp_const (1 : ℝ)).add ((f.locallySquareIntegrable T hT).abs)).const_mul _).add
        (memLp_const M)
    have hmeas : AEStronglyMeasurable U (volume.restrict (Icc 0 T)) :=
      have hc : ContinuousOn U (Icc 0 T) := by
        simpa only [uIcc_of_le hT] using (Uac T hT).continuousOn
      hc.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
    have hD : AEStronglyMeasurable diff (volume.restrict (Icc 0 T)) :=
      ((measurable_deriv ramp).aestronglyMeasurable.mul hmeas |>.add
        (hlip.continuous.measurable.aestronglyMeasurable.mul
          (measurable_deriv U).aestronglyMeasurable)).const_mul δ
    apply B.mono hD
    filter_upwards [diff_bound T hT] with s hs
    repeat rw [Real.norm_eq_abs]
    have hind : S.indicator (fun _ => M) s ≤ M := by
      by_cases hm : s ∈ S <;> simp [hm, hM]
    exact hs.trans ((add_le_add_right hind _).trans (le_abs_self _))
  have Wac (T : ℝ) (hT : 0 ≤ T) :
      AbsolutelyContinuousOnInterval W 0 T := by
    have idL : LipschitzWith 1 (Function.uncurry (fun _ y : ℝ => y)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist x.2 y.2 ≤ (1 : ℝ) * dist x y
      rw [one_mul, Prod.dist_eq]
      exact le_max_right _ _
    exact (ac_along_path idL f hT).add
      ((hlip.lipschitzOnWith.absolutelyContinuousOnInterval.mul (Uac T hT)).const_mul δ)
  obtain ⟨g, gpos, gvel⟩ := exists_path_of_ac Wac
    (fun T hT => (f.locallySquareIntegrable T hT).add (diffLp T hT)) (u := v) (by
      intro T hT
      filter_upwards [path_ae_derivative f hT, ae_U T hT, ae_ramp T hT] with s hsf hsU hsr
      exact hsf.add ((hsr.hasDerivAt.mul hsU.hasDerivAt).const_mul δ))
  refine ⟨g, fun s => by simp only [gpos, W, U, mul_assoc], ?_⟩
  simp only [gvel, v, add_sub_cancel_left]
  let Q (s : ℝ) := 2 * (δ * (L : ℝ))^2 * (1 + (f.velocity s)^2)
  let P := S.indicator (fun _ : ℝ => M^2)
  have hdiff : IntervalIntegrable (fun s => (diff s)^2 / 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (diffLp t ht).integrable_sq.div_const 2
  have hQ : IntervalIntegrable Q volume 0 t := by
    have hv : IntervalIntegrable (fun s => (f.velocity s)^2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact (f.locallySquareIntegrable t ht).integrable_sq
    exact (intervalIntegrable_const.add hv).const_mul _
  have hP : IntervalIntegrable P volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    apply (integrable_indicator_iff hS).mpr
    exact integrableOn_const (by
      rw [Measure.restrict_apply hS]
      exact ((measure_mono inter_subset_right).trans_lt
        (show volume (Icc (0 : ℝ) t) < ⊤ from measure_Icc_lt_top)).ne)
  have hmon : (∫ s in (0 : ℝ)..t, (diff s)^2 / 2) ≤ ∫ s in (0 : ℝ)..t, Q s + P s := by
    apply intervalIntegral.integral_mono_ae_restrict ht hdiff (hQ.add hP)
    filter_upwards [diff_bound t ht] with s hs
    let X := δ * (L : ℝ) * (1 + |f.velocity s|)
    let Y := S.indicator (fun _ : ℝ => M) s
    have hsq : (diff s)^2 ≤ (X + Y)^2 := by
      calc
        _ = |diff s|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hgap : X^2 ≤ Q s := by
      have hb := sq_nonneg (1 - |f.velocity s|)
      rw [show X^2 = (δ * (L : ℝ))^2 * (1 + |f.velocity s|)^2 by dsimp [X]; ring]
      have hv : (|f.velocity s|)^2 = (f.velocity s)^2 := sq_abs _
      have hminor : (1 + |f.velocity s|)^2 ≤ 2 * (1 + (f.velocity s)^2) := by
        nlinarith only [hb, hv]
      have hh := mul_le_mul_of_nonneg_left hminor (sq_nonneg (δ * (L : ℝ)))
      dsimp [Q]
      linarith only [hh]
    have hY : Y^2 = P s := by
      by_cases hm : s ∈ S <;> simp [Y, P, hm]
    nlinarith only [hsq, hgap, hY, sq_nonneg (X - Y)]
  rw [intervalIntegral.integral_add hQ hP] at hmon
  have hPi : (∫ s in (0 : ℝ)..t, P s) = M^2 * (volume (S ∩ Icc 0 t)).toReal := by
    change (∫ s in (0 : ℝ)..t, S.indicator (fun _ => M^2) s) = _
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      integral_indicator_const _ hS, measureReal_restrict_apply hS, measureReal_def, smul_eq_mul,
      mul_comm]
  have hQi : (∫ s in (0 : ℝ)..t, Q s) = 2 * (δ * (L : ℝ))^2 * (t + 2 * energy f t) := by
    change (∫ s in (0 : ℝ)..t, 2 * (δ * (L : ℝ))^2 * (1 + (f.velocity s)^2)) = _
    have he : (∫ s in (0 : ℝ)..t, (f.velocity s)^2) = 2 * energy f t := by
      have hhalf := energy_sub f le_rfl ht
      rw [energy_zero, sub_zero] at hhalf
      calc
        _ = 2 * (∫ s in (0 : ℝ)..t, (f.velocity s)^2 / 2) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          ext s
          ring
        _ = _ := by rw [← hhalf]
    have hv' : IntervalIntegrable (fun s => (f.velocity s)^2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact (f.locallySquareIntegrable t ht).integrable_sq
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hv',
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, he]
  rw [hQi, hPi] at hmon
  exact hmon.trans (by gcongr)

end Lip2105

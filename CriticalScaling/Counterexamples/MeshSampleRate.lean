import CriticalScaling.Continuous.Continuous
import CriticalScaling.Counterexamples.MovingLine

/-! Continuous upper and lower environments with the same ODE, but
different critical profiles at (t, x, κ) = (1, 3, 3). -/

namespace MeshSampling2105

open Set Filter MeasureTheory OMA.S_arxiv_2105_06985 Lip2105
open Refute2105 (cut bump upper traj cut_contDiff bump_contDiff cut_le_one cut_nonneg
  cut_deriv_bound cut_eq_one cut_eq_zero bump_zero upper_smooth upper_trajectory upper_along line)
open scoped Topology

noncomputable section

private def width : ℝ := 1 / 10

private lemma width_pos : 0 < width := by norm_num [width]

def low : Growth := fun s _ => 1 + cut width s

def high : Growth := upper width

lemma bounds (s y : ℝ) : 1 ≤ low s y ∧ low s y ≤ high s y ∧ high s y ≤ 2 := by
  have hc0 := cut_nonneg width s
  have hc1 := cut_le_one width s
  have hb0 : 0 ≤ bump width (y - 3 * s) := Real.smoothTransition.nonneg _
  have hb1 : bump width (y - 3 * s) ≤ 1 := Real.smoothTransition.le_one _
  unfold low high upper
  refine ⟨by linarith only [hc0], ?_, ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) hb0]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hb1)]

lemma time_zero_eq (y : ℝ) : high 0 y = low 0 y := by
  have h0 := cut_eq_one width_pos (show (0 : ℝ) ≤ width from width_pos.le)
  norm_num [high, low, upper, h0]

private lemma low_contDiff : ContDiff ℝ 1 (Function.uncurry low) := by
  exact contDiff_const.add ((cut_contDiff width).comp contDiff_fst)

lemma low_continuous : Continuous (Function.uncurry low) := low_contDiff.continuous

lemma high_continuous : Continuous (Function.uncurry high) := by
  exact continuous_const.sub
    ((continuous_const.sub ((cut_contDiff width).continuous.comp continuous_fst)).mul
      (continuous_const.sub ((bump_contDiff width).continuous.comp
        (continuous_snd.sub (continuous_const.mul continuous_fst)))))

lemma low_continuousRate : ContinuousRate low :=
  ⟨low_continuous.continuousOn, 1, 2, one_pos, fun s _ y =>
    ⟨(bounds s y).1, (bounds s y).2.1.trans (bounds s y).2.2⟩⟩

lemma high_continuousRate : ContinuousRate high :=
  ⟨high_continuous.continuousOn, 1, 2, one_pos, fun s _ y =>
    ⟨(bounds s y).1.trans (bounds s y).2.1, (bounds s y).2.2⟩⟩

/-- Any rate between these two smooth rates satisfies Definition 4 at zero. -/
theorem good_of_between (r : Growth)
    (hr : ∀ s : ℝ, 0 ≤ s → ∀ y, low s y ≤ r s y ∧ r s y ≤ high s y) :
    GoodGrowthAt r 0 := by
  obtain ⟨A, _, hA⟩ := cut_deriv_bound width_pos
  have hlowSmooth : SmoothGrowth low := by
    refine ⟨low_contDiff.contDiffOn, A, 0, fun s _ y => ⟨?_, ?_⟩⟩
    · have hd := (((cut_contDiff width).differentiable one_ne_zero s).hasDerivAt).const_add 1
      change |deriv (fun u => 1 + cut width u) s| ≤ A
      rw [hd.deriv]
      exact hA s
    · change |deriv (fun _ : ℝ => 1 + cut width s) y| ≤ 0
      simp
  have hhigh := upper_trajectory (d := width) width_pos
  have hlow : CauchyTrajectory low 0 (traj width) := by
    refine ⟨hhigh.1, hhigh.2.1, fun s hs => ?_⟩
    have hd := hhigh.2.2 s hs
    rw [upper_along width_pos hs.le] at hd
    exact hd
  refine ⟨1, 2, fun _ => low, fun _ => high, fun _ => traj width, fun _ => traj width,
    one_pos, one_lt_two, ?_, ?_⟩
  · intro n
    exact ⟨hlowSmooth, upper_smooth width_pos, hlow, hhigh,
      fun s hs y => ⟨(bounds s y).1, (hr s hs y).1, (hr s hs y).2, (bounds s y).2.2⟩⟩
  · intro T _ η hη
    exact Eventually.of_forall (fun _ s _ => by simpa using hη)

private lemma high_line_action (a b : ℝ) :
    action high 1 line a b = (b - a) * (5 / 2) := by
  unfold action
  calc
    (∫ s in a..b, line.velocity s ^ 2 / 2 - high (1 - s) (line.pos s)) =
        ∫ _ in a..b, (5 / 2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s _
      change (-3 : ℝ) ^ 2 / 2 - upper width (1 - s) (3 - 3 * s) = 5 / 2
      unfold upper
      rw [show (3 : ℝ) - 3 * s - 3 * (1 - s) = 0 by ring, bump_zero]
      ring
    _ = _ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]

private lemma high_abs_bound (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |high s y| ≤ 2 := by
  rw [abs_of_nonneg (zero_le_one.trans ((bounds s y).1.trans (bounds s y).2.1))]
  exact (bounds s y).2.2

private lemma high_value_le : cutoffValue high 3 1 3 ≤ ((5 / 2 : ℝ) : EReal) := by
  have hi := integrand_integrable high_continuous.measurable high_abs_bound (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine value_le zero_le_one hi line (by simp [line]) (by simp [line]) ?_ ?_
  · intro a b ha hab hb
    rw [← action_eq (hi line) ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩, high_line_action]
    linarith only [ha, hb]
  · intro s hs
    have eq : cost high 1 line s = action high 1 line 0 s := by
      rw [action_eq (hi line) ⟨le_rfl, zero_le_one⟩ hs]
      simp [cost]
    rw [eq, high_line_action, sub_zero]
    linarith only [hs.2]

theorem high_value_eq : cutoffValue high 3 1 3 = ((5 / 2 : ℝ) : EReal) := by
  refine le_antisymm high_value_le ?_
  unfold cutoffValue
  let τ : {τ : Path → ℝ // IsStoppingRule 1 τ} :=
    ⟨fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ _ => rfl⟩⟩
  refine (le_sInf ?_).trans (le_sSup (mem_range_self τ))
  rintro _ ⟨z, h0, h1, _, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  have hi := integrand_integrable high_continuous.measurable high_abs_bound zero_le_one z
  have hsq := sq_integrable z (a := 0) (b := 1) le_rfl zero_le_one
  have hdisp := disp_sq z (a := 0) (b := 1) le_rfl zero_le_one
  rw [h0, h1, energy_zero, sub_zero, sub_zero] at hdisp
  have hcompare : (∫ u in (0 : ℝ)..1, (z.velocity u)^2 / 2 - 2) ≤ action high 1 z 0 1 :=
    intervalIntegral.integral_mono_on zero_le_one (hsq.sub intervalIntegrable_const) hi
      (fun u _ => sub_le_sub_left (bounds (1 - u) (z.pos u)).2.2 _)
  have hsep : (∫ u in (0 : ℝ)..1, (z.velocity u)^2 / 2 - 2) = energy z 1 - 2 := by
    rw [intervalIntegral.integral_sub hsq intervalIntegrable_const]
    simp [energy]
  rw [hsep] at hcompare
  linarith only [hdisp, hcompare]

/-- Integrated growth for the lower environment over one unit of time. -/
theorem low_unit_growth (z : Path) :
    (∫ u in (0 : ℝ)..1, low (1 - u) (z.pos u)) ≤ 6 / 5 := by
  let g : ℝ → ℝ := fun u => 1 + cut width (1 - u)
  have hg : Continuous g :=
    continuous_const.add ((cut_contDiff width).continuous.comp (continuous_const.sub continuous_id))
  change (∫ u in (0 : ℝ)..1, g u) ≤ 6 / 5
  have head : (∫ u in (0 : ℝ)..(4 / 5), g u) = 4 / 5 := by
    calc
      _ = ∫ _ in (0 : ℝ)..(4 / 5), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
        intro u hu
        dsimp [g]
        rw [cut_eq_zero width_pos (by change 2 * (1 / 10 : ℝ) ≤ 1 - u; linarith only [hu.2]), add_zero]
      _ = _ := by simp
  have tail : (∫ u in (4 / 5 : ℝ)..1, g u) ≤ 2 / 5 := by
    have le := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (4 / 5 : ℝ) ≤ 1)
      (hg.intervalIntegrable _ _) (intervalIntegrable_const (c := (2 : ℝ))) (fun u _ => by
        dsimp [g]
        linarith only [cut_le_one width (1 - u)])
    norm_num at le
    exact le
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable 0 (4 / 5))
    (hg.intervalIntegrable (4 / 5) 1), head]
  linarith only [tail]

private lemma low_unit_action (z : Path) (hz0 : z.pos 0 = 3) (hz1 : z.pos 1 = 0) :
    3 < action low 1 z 0 1 := by
  have hsq := sq_integrable z (a := 0) (b := 1) le_rfl zero_le_one
  have hcont : Continuous (fun u : ℝ => low (1 - u) (z.pos u)) :=
    continuous_const.add ((cut_contDiff width).continuous.comp (continuous_const.sub continuous_id))
  have hdisp := disp_sq z (a := 0) (b := 1) le_rfl zero_le_one
  rw [hz0, hz1, energy_zero, sub_zero, sub_zero] at hdisp
  have hg := low_unit_growth z
  unfold action
  rw [intervalIntegral.integral_sub hsq (hcont.intervalIntegrable 0 1)]
  change 3 < energy z 1 - _
  linarith only [hdisp, hg]

theorem low_value_top : cutoffValue low 3 1 3 = ⊤ := by
  unfold cutoffValue
  let τ : {τ : Path → ℝ // IsStoppingRule 1 τ} :=
    ⟨fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ _ => rfl⟩⟩
  let S : Set EReal := {v | ∃ z : Path, z.pos 0 = 3 ∧ z.pos 1 = 0 ∧
    (∀ a ∈ Icc (0 : ℝ) (1 : ℝ), action low 1 z a 1 < 3) ∧
    v = (action low 1 z 0 1 : EReal)}
  have hS : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨z, h0, h1, hcut, _⟩
    exact (low_unit_action z h0 h1).not_gt (hcut 0 ⟨le_rfl, zero_le_one⟩)
  have h := le_sSup (mem_range_self τ :
    sInf S ∈ range (fun σ : {σ : Path → ℝ // IsStoppingRule 1 σ} =>
      sInf {v : EReal | ∃ z : Path, z.pos 0 = 3 ∧ z.pos 1 = 0 ∧
        (∀ a ∈ Icc (0 : ℝ) (σ.val z), action low 1 z a (σ.val z) < 3) ∧
        v = (action low 1 z 0 (σ.val z) : EReal)}))
  change sInf S ≤ _ at h
  rw [hS, sInf_empty] at h
  exact top_le_iff.mp h

end

end MeshSampling2105

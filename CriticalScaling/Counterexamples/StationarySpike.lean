import CriticalScaling.Jumps.Periodic
import CriticalScaling.Counterexamples.MovingLine

/-! A high rate at one spatial point, persistent in time, refutes the formula. -/

namespace StationarySpike2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985 Lip2105
open scoped ENNReal Topology

noncomputable section

def rate : Growth := fun _ y => if y = -3 then 18 else 1

private def baseline : Growth := fun _ _ => 1

theorem rate_measurable : Measurable (Function.uncurry rate) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const measurable_const

private def envelope : Growth := fun _ y => 1 + 17 * Refute2105.bump 1 (y + 3)

private lemma envelope_bounds (s y : ℝ) : 1 ≤ envelope s y ∧ rate s y ≤ envelope s y ∧
    envelope s y ≤ 18 := by
  have h0 := Real.smoothTransition.nonneg (1 - (2 * (y + 3) / 1) ^ 2)
  have h1 := Real.smoothTransition.le_one (1 - (2 * (y + 3) / 1) ^ 2)
  change 0 ≤ Refute2105.bump 1 (y + 3) at h0
  change Refute2105.bump 1 (y + 3) ≤ 1 at h1
  refine ⟨by unfold envelope; linarith, ?_, by unfold envelope; linarith⟩
  by_cases hy : y = -3
  · subst y
    norm_num [rate, envelope, Refute2105.bump_zero]
  · simp only [rate, if_neg hy, envelope]
    linarith

/-- At the starting point zero the smooth envelopes have the same trajectory, since their
bump is supported at negative positions. -/
theorem rate_good : GoodGrowthAt rate 0 := by
  obtain ⟨L, _, hL⟩ := Refute2105.bump_deriv_bound (d := 1) one_pos
  have smooth : SmoothGrowth envelope := by
    refine ⟨?_, 0, 17 * L, fun s _ y => ⟨?_, ?_⟩⟩
    · exact (contDiff_const.add (contDiff_const.mul ((Refute2105.bump_contDiff 1).comp
        (contDiff_snd.add contDiff_const)))).contDiffOn
    · simp [envelope]
    · have hd := ((Refute2105.bump_contDiff 1).differentiable one_ne_zero (y + 3)).hasDerivAt
      have hj := ((hd.comp y ((hasDerivAt_id y).add_const 3)).const_mul 17).const_add 1
      change |deriv (fun z => 1 + 17 * Refute2105.bump 1 (z + 3)) y| ≤ 17 * L
      have hj' : HasDerivAt (fun z : ℝ => 1 + 17 * Refute2105.bump 1 (z + 3))
          (17 * deriv (Refute2105.bump 1) (y + 3)) y := by
        simpa only [Function.comp_apply, id_eq, mul_one] using hj
      rw [hj'.deriv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 17)]
      exact mul_le_mul_of_nonneg_left (hL (y + 3)) (by norm_num)
  let X : ℝ → ℝ := fun s => Real.sqrt 2 * s
  have hbump (s : ℝ) (hs : 0 ≤ s) : envelope s (X s) = 1 := by
    have hx : 0 ≤ X s := mul_nonneg (Real.sqrt_nonneg 2) hs
    unfold envelope
    rw [Refute2105.bump_eq_zero one_pos (le_trans (show (1 : ℝ) / 2 ≤ X s + 3 by linarith)
      (le_abs_self _))]
    ring
  have hX : X 0 = 0 ∧ ContinuousOn X (Ici (0 : ℝ)) :=
    ⟨by simp [X], (continuous_const.mul continuous_id).continuousOn⟩
  have hvel (s : ℝ) : HasDerivAt X (Real.sqrt 2) s := by
    simpa [X] using (hasDerivAt_id s).const_mul (Real.sqrt 2)
  refine ⟨1, 18, fun _ => baseline, fun _ => envelope, fun _ => X, fun _ => X,
    one_pos, by norm_num, fun _ => ?_, fun _ _ η hη => Eventually.of_forall (fun _ s _ => ?_)⟩
  · refine ⟨⟨contDiffOn_const, 0, 0, fun s _ y => ?_⟩, smooth,
      ⟨hX.1, hX.2, fun s _ => by simpa [baseline] using hvel s⟩,
      ⟨hX.1, hX.2, fun s hs => ?_⟩, fun s _ y => ?_⟩
    · change |deriv (fun _ : ℝ => (1 : ℝ)) s| ≤ 0 ∧
        |deriv (fun _ : ℝ => (1 : ℝ)) y| ≤ 0
      simp
    · change HasDerivAt X (Real.sqrt (2 * envelope s (X s))) s
      rw [hbump s hs.le, mul_one]
      exact hvel s
    · exact ⟨le_rfl, by unfold baseline rate; split <;> norm_num,
        (envelope_bounds s y).2.1, (envelope_bounds s y).2.2⟩
  · simpa using hη

private def grid (j : ℕ) : ℝ := if j < 2 then -3 else 0
private def waitPath : Path := pwPath (1 / 2) 2 grid

private lemma wait_position {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1 / 2) :
    waitPath.pos s = -3 := by
  have h := pw_block (τ := 1 / 2) (P := 2) (Y := grid) (q := 0) (by norm_num)
    (by omega) (s := s) (by simpa using hs) (by simpa using hu)
  simpa [waitPath, grid] using h

private lemma travel_position {s : ℝ} (hs : 1 / 2 ≤ s) (hu : s ≤ 1) :
    waitPath.pos s = -3 + 6 * (s - 1 / 2) := by
  have h := pw_block (τ := 1 / 2) (P := 2) (Y := grid) (q := 1) (by norm_num)
    (by omega) (s := s) (by simpa using hs) (by norm_num; linarith)
  unfold waitPath
  rw [h]
  norm_num [grid]
  ring

private lemma wait_integrand {s : ℝ} (hs : 0 ≤ s) (hu : s < 1 / 2) :
    integrand rate 1 waitPath s = -18 := by
  have v := slope_block (τ := 1 / 2) (P := 2) (Y := grid) (q := 0) (by norm_num)
    (by omega) (u := s) (by simpa using hs) (by simpa using hu)
  have vz : waitPath.velocity s = 0 := by simpa [waitPath, pwPath, grid] using v
  simp [integrand, vz, wait_position hs hu.le, rate]

private lemma travel_integrand {s : ℝ} (hs : 1 / 2 < s) (hu : s < 1) :
    integrand rate 1 waitPath s = 17 := by
  have v := slope_block (τ := 1 / 2) (P := 2) (Y := grid) (q := 1) (by norm_num)
    (by omega) (u := s) (by simpa using hs.le) (by norm_num; linarith)
  have vz : waitPath.velocity s = 6 := by
    norm_num [grid] at v
    exact v
  have hn : waitPath.pos s ≠ -3 := by rw [travel_position hs.le hu.le]; linarith
  norm_num [integrand, vz, rate, hn]

private lemma rate_abs_bound (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |rate s y| ≤ 18 := by
  unfold rate
  split <;> norm_num

private lemma wait_cost {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1 / 2) :
    cost rate 1 waitPath s = -18 * s := by
  unfold cost
  have he : (∫ u in (0 : ℝ)..s, integrand rate 1 waitPath u) = ∫ _ in (0 : ℝ)..s, (-18 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with u hu' hm
    rw [uIoc_of_le hs] at hm
    exact wait_integrand hm.1.le (lt_of_le_of_ne (hm.2.trans hu) hu')
  rw [he, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma travel_cost {s : ℝ} (hs : 1 / 2 ≤ s) (hu : s ≤ 1) :
    cost rate 1 waitPath s = -9 + 17 * (s - 1 / 2) := by
  have hi := integrand_integrable rate_measurable rate_abs_bound zero_le_one waitPath
  have hi' (b : ℝ) (hb : 0 ≤ b) (hbu : b ≤ 1) :
      IntervalIntegrable (integrand rate 1 waitPath) volume 0 b := by
    apply hi.mono_set
    rw [uIcc_of_le hb, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hbu
  have hc := intervalIntegral.integral_interval_sub_left (hi' s (by linarith) hu)
    (hi' (1 / 2) (by norm_num) (by norm_num))
  have he : (∫ u in (1 / 2 : ℝ)..s, integrand rate 1 waitPath u) = ∫ _ in (1 / 2 : ℝ)..s, (17 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu' hm
    rw [uIoc_of_le hs] at hm
    exact travel_integrand hm.1 (lt_of_le_of_ne (hm.2.trans hu) hu')
  rw [he, intervalIntegral.integral_const, smul_eq_mul] at hc
  change cost rate 1 waitPath s - cost rate 1 waitPath (1 / 2) = _ at hc
  rw [wait_cost (by norm_num) le_rfl] at hc
  linarith

/-- The game permits a wait at the isolated high point, and gives zero at that point. -/
theorem spike_cutoffValue : cutoffValue rate 9 1 (-3) = 0 := by
  apply le_antisymm
  · have hi := integrand_integrable rate_measurable rate_abs_bound zero_le_one
    have ht : waitPath.pos 1 = 0 := by rw [travel_position (by norm_num) le_rfl]; norm_num
    have h0 : waitPath.pos 0 = -3 := wait_position le_rfl (by norm_num)
    have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : cost rate 1 waitPath s ≤ 0 := by
      by_cases h : s ≤ 1 / 2
      · rw [wait_cost hs.1 h]; linarith [hs.1]
      · rw [travel_cost (le_of_not_ge h) hs.2]; linarith [hs.2]
    have hl (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : -9 ≤ cost rate 1 waitPath s := by
      by_cases h : s ≤ 1 / 2
      · rw [wait_cost hs.1 h]; linarith
      · rw [travel_cost (le_of_not_ge h) hs.2]; linarith [le_of_not_ge h]
    have hv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        cost rate 1 waitPath b - cost rate 1 waitPath a < 9 := by
      intro a b ha hab hbt
      have ham : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hbt⟩
      have hbm : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hbt⟩
      by_cases hh : b ≤ 1 / 2
      · rw [wait_cost ha (hab.trans hh), wait_cost hbm.1 hh]; linarith
      · have hfin := travel_cost (le_of_not_ge hh) hbt
        linarith only [hfin, hl a ham, hbt]
    simpa using (value_le zero_le_one hi waitPath h0 ht hv hb)
  · unfold cutoffValue
    let τ : {τ : Path → ℝ // IsStoppingRule 1 τ} :=
      ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ _ _ => rfl⟩⟩
    refine (le_sInf ?_).trans (le_sSup (mem_range_self τ))
    rintro _ ⟨z, _, _, _, rfl⟩
    simp [τ, action]

private lemma baseline_value_lower :
    ((7 / 2 : ℝ) : EReal) ≤ cutoffValue baseline 9 1 (-3) := by
  unfold cutoffValue
  let τ : {τ : Path → ℝ // IsStoppingRule 1 τ} :=
    ⟨fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ _ => rfl⟩⟩
  refine (le_sInf ?_).trans (le_sSup (mem_range_self τ))
  rintro _ ⟨z, hz0, hz1, _, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  have he := disp_sq z (a := 0) (b := 1) le_rfl zero_le_one
  rw [hz0, hz1, energy_zero, sub_zero, sub_zero] at he
  have hsq := sq_integrable z (a := 0) (b := 1) le_rfl zero_le_one
  change (7 / 2 : ℝ) ≤ (∫ u in (0 : ℝ)..1, (z.velocity u)^2 / 2 - 1)
  rw [intervalIntegral.integral_sub hsq intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  change (7 / 2 : ℝ) ≤ energy z 1 - 1
  nlinarith only [he]

/-- At the same point the homogeneous rate has value 7/2. -/
theorem constant_rate_cutoffValue :
    cutoffValue (fun _ _ => 1) 9 1 (-3) = ((7 / 2 : ℝ) : EReal) := by
  change cutoffValue baseline 9 1 (-3) = _
  refine le_antisymm ?_ baseline_value_lower
  let straight : Path :=
    ⟨fun s => -3 + 3 * s, fun _ => 3, fun _ _ => memLp_const _, fun s _ => by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]⟩
  have hc (s : ℝ) : cost baseline 1 straight s = (7 / 2) * s := by
    norm_num [cost, integrand, baseline, straight, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
    ring
  have hi := integrand_integrable (r := baseline) measurable_const
    (fun _ _ _ => by norm_num [baseline]) (B := 1) zero_le_one
  refine value_le zero_le_one hi straight (by norm_num [straight]) (by norm_num [straight]) ?_ ?_
  · intro a b ha hab hbt
    rw [hc, hc]
    linarith
  · intro s hs
    rw [hc]
    linarith [hs.2]

/-- Arbitrarily fine space steps avoid the single high point for every integer capacity. -/
theorem exists_avoiding_space_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ Ioo 0 δ, ∀ K : ℕ, 2 ≤ K → ∀ i : ℤ,
      (9 / Real.log (K : ℝ)) * (i : ℝ) * h ≠ -3 := by
  let excluded : Set ℝ := range (fun p : ℕ × ℤ =>
    (-3 : ℝ) / ((9 / Real.log (p.1 : ℝ)) * (p.2 : ℝ)))
  have hnull : volume excluded = 0 := (countable_range _).measure_zero _
  have hnot : ¬ Ioo (0 : ℝ) δ ⊆ excluded := by
    intro h
    have hzero := measure_mono_null h hnull
    rw [Real.volume_Ioo, sub_zero] at hzero
    exact (ENNReal.ofReal_pos.mpr hδ).ne' hzero
  obtain ⟨h, hh, hex⟩ := not_subset.mp hnot
  refine ⟨h, hh, fun K _ i hi => hex ⟨(K, i), ?_⟩⟩
  have hden : (9 / Real.log (K : ℝ)) * (i : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hi
    norm_num at hi
  change (-3 : ℝ) / ((9 / Real.log (K : ℝ)) * (i : ℝ)) = h
  exact (div_eq_iff hden).mpr (hi.symm.trans (mul_comm _ _))

/-- A static spatial spike suffices to disprove the convergence, with the background
process sampled exactly on a family of arbitrarily fine meshes. -/
theorem stationary_spike_disproof : ¬ (type_of% @OMA.S_arxiv_2105_06985.main) := by
  intro claim
  have hsp := (claim rate rate_measurable rate_good 9 (by norm_num) 1 zero_le_one (-3)).2
  rw [spike_cutoffValue] at hsp
  have bcont : ContinuousRate baseline :=
    ⟨continuousOn_const, 1, 1, one_pos, fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
  have hbg := (continuous_solution baseline measurable_const bcont 9 (by norm_num)
    1 zero_le_one (-3)).2
  let U : Set EReal := Iio 1
  let V : Set EReal := Ioi 2
  obtain ⟨δs, hδs, Hs⟩ := hsp U (Iio_mem_nhds (by norm_num)) (1 / 2) (by norm_num)
  have hV : V ∈ 𝓝 (cutoffValue baseline 9 1 (-3)) := by
    apply Ioi_mem_nhds
    change ((2 : ℝ) : EReal) < cutoffValue baseline 9 1 (-3)
    exact (EReal.coe_lt_coe_iff.mpr (show (2 : ℝ) < 7 / 2 by norm_num)).trans_le
      baseline_value_lower
  obtain ⟨δb, hδb, Hb⟩ := hbg V hV (1 / 2) (by norm_num)
  let d := min δs δb / 2
  have hd : 0 < d := half_pos (lt_min hδs hδb)
  have hds : d < δs := (half_lt_self (lt_min hδs hδb)).trans_le (min_le_left _ _)
  have hdb : d < δb := (half_lt_self (lt_min hδs hδb)).trans_le (min_le_right _ _)
  obtain ⟨h, hh, avoid⟩ := exists_avoiding_space_step (mul_pos (lt_min hδs hδb) hd)
  have hhs : h < δs * d := hh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)
  have hhb : h < δb * d := hh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le)
  obtain ⟨Ks, hKs⟩ := Hs d h hd hds hh.1 hhs (Refute2105.law d) (Refute2105.law_valid hd)
  obtain ⟨Kb, hKb⟩ := Hb d h hd hdb hh.1 hhb (Refute2105.law d) (Refute2105.law_valid hd)
  let K := max (max 2 Ks) (max 2 Kb)
  have hK : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  let ε := 9 / Real.log (K : ℝ)
  let P := tapeLaw rate (Refute2105.law d) ε d h
  let A : Set Tape := {ω | logDensity 9 d h 1 (-3) K ω ∉ U}
  let B : Set Tape := {ω | logDensity 9 d h 1 (-3) K ω ∉ V}
  have heq : P = tapeLaw baseline (Refute2105.law d) ε d h := by
    have hf : factorLaw rate (Refute2105.law d) ε d h =
        factorLaw baseline (Refute2105.law d) ε d h := by
      funext i
      simp [factorLaw, rate, baseline, ε, avoid K hK i.2.1]
    unfold P tapeLaw
    rw [hf]
  have hA : P A < ENNReal.ofReal (1 / 2) := hKs K (le_max_left _ _)
  have hB : P B < ENNReal.ofReal (1 / 2) := by
    rw [heq]
    exact hKb K (le_max_right _ _)
  have cover : A ∪ B = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hu : logDensity 9 d h 1 (-3) K ω ∈ U
    · refine Or.inr fun hv => ?_
      change logDensity 9 d h 1 (-3) K ω < 1 at hu
      change 2 < logDensity 9 d h 1 (-3) K ω at hv
      exact (not_lt_of_ge (show (1 : EReal) ≤ 2 by norm_num)) (hv.trans hu)
    · exact Or.inl hu
  have hone : P univ = 1 := by unfold P tapeLaw; exact measure_univ
  have hsum : (1 : ℝ≥0∞) ≤ P A + P B := by
    rw [← hone, ← cover]
    exact measure_union_le _ _
  have hlt := ENNReal.add_lt_add hA hB
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hlt
  norm_num at hlt
  exact (hsum.trans_lt hlt).false

end

end StationarySpike2105

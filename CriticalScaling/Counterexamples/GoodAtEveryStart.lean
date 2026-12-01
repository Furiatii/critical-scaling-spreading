import CriticalScaling.Counterexamples.StationarySpike

/-! Definition 4 leaves the initial position free. Both counterexample rates are good
at every initial position, not only at zero. -/

namespace AllStarts2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985 Refute2105
open scoped ENNReal Topology

noncomputable section

/-- A global solution of the autonomous equation `u' = f u` for a positive bounded field. -/
lemma exists_flow {f : ℝ → ℝ} (hf : Continuous f) {m M : ℝ} (hm : 0 < m)
    (lo : ∀ w, m ≤ f w) (hi : ∀ w, f w ≤ M) (w0 : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = w0 ∧ ∀ s, HasDerivAt u (f (u s)) s := by
  have fpos (w : ℝ) : 0 < f w := hm.trans_le (lo w)
  have Mpos : 0 < M := (fpos 0).trans_le (hi 0)
  have gc : Continuous (fun w => (f w)⁻¹) := hf.inv₀ fun w => (fpos w).ne'
  let T : ℝ → ℝ := fun w => ∫ x in w0..w, (f x)⁻¹
  have der (w : ℝ) : HasDerivAt T (f w)⁻¹ w := (gc.integral_hasStrictDerivAt w0 w).hasDerivAt
  have grow (a b : ℝ) (hab : a ≤ b) : (b - a) / M ≤ T b - T a := by
    have e : T b - T a = ∫ x in a..b, (f x)⁻¹ :=
      intervalIntegral.integral_interval_sub_left (gc.intervalIntegrable _ _)
        (gc.intervalIntegrable _ _)
    have h : (∫ _ in a..b, M⁻¹) ≤ ∫ x in a..b, (f x)⁻¹ :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (gc.intervalIntegrable _ _)
        (fun x _ => inv_anti₀ (fpos x) (hi x))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at h
    rw [e]
    exact h
  have mono : StrictMono T := fun a b hab => by
    have h := grow a b hab.le
    have : 0 < (b - a) / M := div_pos (sub_pos.mpr hab) Mpos
    linarith
  have T0 : T w0 = 0 := intervalIntegral.integral_same
  have cont : Continuous T := continuous_iff_continuousAt.mpr fun w => (der w).continuousAt
  have top : Tendsto T atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨max w0 (w0 + M * b), fun w hw => ?_⟩
    have h0 : w0 ≤ w := (le_max_left _ _).trans hw
    have h1 : w0 + M * b ≤ w := (le_max_right _ _).trans hw
    have h := grow w0 w h0
    rw [T0, sub_zero] at h
    refine le_trans ?_ h
    rw [le_div_iff₀ Mpos]
    nlinarith
  have bot : Tendsto T atBot atBot := by
    refine tendsto_atBot_atBot.mpr fun b => ⟨min w0 (w0 + M * b), fun w hw => ?_⟩
    have h0 : w ≤ w0 := hw.trans (min_le_left _ _)
    have h1 : w ≤ w0 + M * b := hw.trans (min_le_right _ _)
    have h := grow w w0 h0
    rw [T0, zero_sub] at h
    have h2 : -b ≤ (w0 - w) / M := by
      rw [le_div_iff₀ Mpos]
      nlinarith
    linarith
  have surj : Function.Surjective T := cont.surjective top bot
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective T mono surj
  have ee (w : ℝ) : e w = T w := rfl
  refine ⟨e.symm, ?_, fun s => ?_⟩
  · apply e.injective
    rw [e.apply_symm_apply, ee, T0]
  · have right : ∀ y, T (e.symm y) = y := fun y => by rw [← ee, e.apply_symm_apply]
    have h := HasDerivAt.of_local_left_inverse (f := T) (f' := (f (e.symm s))⁻¹) (g := e.symm)
      (a := s) e.symm.continuous.continuousAt (der (e.symm s))
      (inv_ne_zero (fpos _).ne') (Eventually.of_forall right)
    rwa [inv_inv] at h

/-- A trajectory that moves at speed `√2` outside a thin strip, crossed at relative
speed at least one, stays close to the free trajectory. -/
lemma close_to_free {X g w : ℝ → ℝ} {x0 M d : ℝ} (hd : 0 < d) (hg : Continuous g)
    (hX : ∀ s, HasDerivAt X (g s) s) (X0 : X 0 = x0)
    (lo : ∀ s, Real.sqrt 2 ≤ g s) (hi : ∀ s, g s ≤ M)
    (outside : ∀ s, d / 2 ≤ |w s| → g s = Real.sqrt 2)
    (fast : ∀ a b, a ≤ b → b - a ≤ |w b - w a|) {s : ℝ} (hs : 0 ≤ s) :
    |x0 + Real.sqrt 2 * s - X s| ≤ (M - Real.sqrt 2) * (2 * d) := by
  have M0 : 0 ≤ M - Real.sqrt 2 := sub_nonneg.mpr ((lo 0).trans (hi 0))
  have hc : Continuous (fun u => g u - Real.sqrt 2) := hg.sub continuous_const
  have eq : X s - (x0 + Real.sqrt 2 * s) = ∫ u in (0 : ℝ)..s, (g u - Real.sqrt 2) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hX u)
        (hg.intervalIntegrable _ _), intervalIntegral.integral_const, X0, smul_eq_mul]
    ring
  have nonneg : 0 ≤ ∫ u in (0 : ℝ)..s, (g u - Real.sqrt 2) :=
    intervalIntegral.integral_nonneg hs fun u _ => sub_nonneg.mpr (lo u)
  have bound : (∫ u in (0 : ℝ)..s, (g u - Real.sqrt 2)) ≤ (M - Real.sqrt 2) * (2 * d) := by
    by_cases h : ∃ a ∈ Icc (0 : ℝ) s, |w a| < d / 2
    swap
    · have z : (∫ u in (0 : ℝ)..s, (g u - Real.sqrt 2)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro u hu
          rw [uIcc_of_le hs] at hu
          have : d / 2 ≤ |w u| := not_lt.mp fun c => h ⟨u, hu, c⟩
          simp [outside u this]
      rw [z]
      positivity
    obtain ⟨a, ha, haw⟩ := h
    let S : Set ℝ := Icc (a - d) (a + d)
    have point (u : ℝ) (hu : u ∈ Icc (0 : ℝ) s) :
        g u - Real.sqrt 2 ≤ S.indicator (fun _ => M - Real.sqrt 2) u := by
      by_cases huw : |w u| < d / 2
      · have diff : |w u - w a| ≤ d := by
          have := abs_sub (w u) (w a)
          linarith
        have near : u ∈ S := by
          rcases le_total u a with hua | hau
          · have := fast u a hua
            rw [abs_sub_comm] at this
            exact ⟨by linarith, by linarith⟩
          · have := fast a u hau
            exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem near]
        linarith [hi u]
      · rw [outside u (not_lt.mp huw), sub_self]
        exact indicator_nonneg (fun _ _ => M0) u
    have int : Integrable (S.indicator (fun _ : ℝ => M - Real.sqrt 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (measure_Icc_lt_top.ne))
    have step := intervalIntegral.integral_mono_on hs (hc.intervalIntegrable 0 s)
      int.intervalIntegrable point
    have whole : (∫ u in (0 : ℝ)..s, S.indicator (fun _ => M - Real.sqrt 2) u) ≤
        (M - Real.sqrt 2) * (2 * d) := by
      rw [intervalIntegral.integral_of_le hs]
      calc
        _ ≤ ∫ u : ℝ, S.indicator (fun _ => M - Real.sqrt 2) u :=
          setIntegral_le_integral int (Eventually.of_forall fun u =>
            indicator_nonneg (fun _ _ => M0) u)
        _ = _ := by
          rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
    exact step.trans whole
  rw [abs_sub_comm, eq, abs_of_nonneg nonneg]
  exact bound

/-- The bumped envelopes are smooth growth rates. -/
lemma bumped_smooth {d A c k : ℝ} (hd : 0 < d) (hA : 0 ≤ A) :
    SmoothGrowth (fun s y => 1 + A * bump d (y + (c * s + k))) := by
  obtain ⟨B, hB0, hB⟩ := bump_deriv_bound hd
  have hb (u : ℝ) : HasDerivAt (bump d) (deriv (bump d) u) u :=
    ((bump_contDiff d).differentiable one_ne_zero u).hasDerivAt
  constructor
  · apply ContDiff.contDiffOn
    unfold Function.uncurry
    exact contDiff_const.add (contDiff_const.mul ((bump_contDiff d).comp
      (contDiff_snd.add ((contDiff_const.mul contDiff_fst).add contDiff_const))))
  refine ⟨A * (B * |c|), A * B, fun s _ y => ⟨?_, ?_⟩⟩
  · have inner : HasDerivAt (fun u : ℝ => y + (c * u + k)) c s := by
      simpa using (((hasDerivAt_id s).const_mul c).add_const k).const_add y
    have total : HasDerivAt (fun u => 1 + A * bump d (y + (c * u + k)))
        (A * (deriv (bump d) (y + (c * s + k)) * c)) s :=
      (((hb _).comp s inner).const_mul A).const_add 1
    rw [total.deriv, abs_mul, abs_of_nonneg hA, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)) hA
  · have inner : HasDerivAt (fun v : ℝ => v + (c * s + k)) 1 y := (hasDerivAt_id y).add_const _
    have total : HasDerivAt (fun v => 1 + A * bump d (v + (c * s + k)))
        (A * (deriv (bump d) (y + (c * s + k)) * 1)) y :=
      (((hb _).comp y inner).const_mul A).const_add 1
    rw [total.deriv, abs_mul, abs_of_nonneg hA, mul_one]
    exact mul_le_mul_of_nonneg_left (hB _) hA

/-- A rate equal to one off the line `y + c s + k = 0` and at most `1 + A` is good at
every initial position, if the envelope trajectories cross the line with relative speed
at least one. -/
lemma good_of_thin_line {r : Growth} {A c k : ℝ} (hA : 0 < A)
    (low : ∀ s y, 1 ≤ r s y) (high : ∀ s y, r s y ≤ 1 + A)
    (off : ∀ s y, y + (c * s + k) ≠ 0 → r s y = 1)
    (cross : (∀ v ∈ Icc (Real.sqrt 2) (Real.sqrt (2 * (1 + A))), 1 ≤ v + c) ∨
      (∀ v ∈ Icc (Real.sqrt 2) (Real.sqrt (2 * (1 + A))), v + c ≤ -1))
    (x0 : ℝ) : GoodGrowthAt r x0 := by
  let dn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < dn n := by dsimp [dn]; positivity
  let env (n : ℕ) : Growth := fun s y => 1 + A * bump (dn n) (y + (c * s + k))
  have b0 (d w : ℝ) : 0 ≤ bump d w := Real.smoothTransition.nonneg _
  have b1 (d w : ℝ) : bump d w ≤ 1 := Real.smoothTransition.le_one _
  let M := Real.sqrt (2 * (1 + A))
  have speed (d w : ℝ) : Real.sqrt (2 * (1 + A * bump d w)) ∈ Icc (Real.sqrt 2) M := by
    constructor
    · exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hA.le (b0 d w)])
    · exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left (b1 d w) hA.le])
  have flow (n : ℕ) : ∃ w : ℝ → ℝ, w 0 = x0 + k ∧
      ∀ s, HasDerivAt w (Real.sqrt (2 * (1 + A * bump (dn n) (w s))) + c) s := by
    let F (w : ℝ) := Real.sqrt (2 * (1 + A * bump (dn n) w)) + c
    have Fc : Continuous F := (Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.add (continuous_const.mul (bump_contDiff _).continuous)))).add
      continuous_const
    rcases cross with up | down
    · exact exists_flow Fc one_pos (M := M + c) (fun w => up _ (speed _ w))
        (fun w => by have := (speed (dn n) w).2; dsimp [F]; linarith) (x0 + k)
    · have Gc : Continuous (fun u => -F (-u)) := (Fc.comp continuous_neg).neg
      obtain ⟨u, u0, hu⟩ := exists_flow Gc one_pos (M := -(Real.sqrt 2 + c))
        (fun u => by have := down _ (speed (dn n) (-u)); dsimp [F]; linarith)
        (fun u => by have := (speed (dn n) (-u)).1; dsimp [F]; linarith) (-(x0 + k))
      refine ⟨fun s => -u s, by simp [u0], fun s => ?_⟩
      have h := (hu s).neg
      simp only [neg_neg] at h
      exact h
  choose w w0 hw using flow
  let z (n : ℕ) (s : ℝ) := w n s - (c * s + k)
  have hz (n : ℕ) (s : ℝ) :
      HasDerivAt (z n) (Real.sqrt (2 * (1 + A * bump (dn n) (w n s)))) s := by
    have h := (hw n s).sub (((hasDerivAt_id s).const_mul c).add_const k)
    simp only [mul_one, add_sub_cancel_right] at h
    exact h
  have wc (n : ℕ) : Continuous (w n) :=
    continuous_iff_continuousAt.mpr fun s => (hw n s).continuousAt
  have z0 (n : ℕ) : z n 0 = x0 := by simp [z, w0]
  have along (n : ℕ) (s : ℝ) : env n s (z n s) = 1 + A * bump (dn n) (w n s) := by
    simp only [env, z, sub_add_cancel]
  let free (s : ℝ) := x0 + Real.sqrt 2 * s
  have hfree (s : ℝ) : HasDerivAt free (Real.sqrt 2) s := by
    have h := ((hasDerivAt_id s).const_mul (Real.sqrt 2)).const_add x0
    rw [mul_one] at h
    exact h
  refine ⟨1, 1 + A, fun _ _ _ => 1, env, fun _ => free, z, one_pos, by linarith,
    fun n => ?_, fun T _ η hη => ?_⟩
  · refine ⟨⟨contDiffOn_const, 0, 0, fun s _ y => by simp⟩,
      bumped_smooth (pos n) hA.le, ?_, ?_, fun s _ y => ?_⟩
    · refine ⟨by simp [free], (continuous_iff_continuousAt.mpr fun s =>
        (hfree s).continuousAt).continuousOn, fun s _ => ?_⟩
      simpa using hfree s
    · refine ⟨z0 n, (continuous_iff_continuousAt.mpr fun s =>
        (hz n s).continuousAt).continuousOn, fun s _ => ?_⟩
      rw [along]
      exact hz n s
    · refine ⟨le_rfl, low s y, ?_, ?_⟩
      · by_cases h : y + (c * s + k) = 0
        · simp only [env, h, bump_zero, mul_one]
          exact high s y
        · rw [off s y h]
          simp only [env]
          linarith [mul_nonneg hA.le (b0 (dn n) (y + (c * s + k)))]
      · simp only [env]
        linarith [mul_le_mul_of_nonneg_left (b1 (dn n) (y + (c * s + k))) hA.le]
  · have lim : Tendsto (fun n : ℕ => (M - Real.sqrt 2) * (2 * dn n)) atTop
        (𝓝 ((M - Real.sqrt 2) * (2 * 0))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_mul _
    rw [mul_zero, mul_zero] at lim
    filter_upwards [lim.eventually (Iio_mem_nhds hη)] with n hn s hs
    refine lt_of_le_of_lt ?_ hn
    have gc : Continuous (fun u => Real.sqrt (2 * (1 + A * bump (dn n) (w n u)))) :=
      Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add
        (continuous_const.mul ((bump_contDiff _).continuous.comp (wc n)))))
    refine close_to_free (w := w n) (pos n) gc (hz n) (z0 n)
      (fun u => (speed _ _).1) (fun u => (speed _ _).2) (fun u far => ?_) (fun a b hab => ?_) hs.1
    · rw [bump_eq_zero (pos n) far, mul_zero, add_zero, mul_one]
    · have dw : Differentiable ℝ (w n) := fun u => (hw n u).differentiableAt
      rcases cross with up | down
      · have h := mul_sub_le_image_sub_of_le_deriv dw (C := 1)
          (fun u => by rw [(hw n u).deriv]; exact up _ (speed _ _)) hab
        rw [one_mul] at h
        exact h.trans (le_abs_self _)
      · have h := image_sub_le_mul_sub_of_deriv_le dw (C := -1)
          (fun u => by rw [(hw n u).deriv]; exact down _ (speed _ _)) hab
        exact le_trans (by linarith) (neg_le_abs _)

/-- The moving-line rate is good at every initial position. -/
theorem line_rate_good_everywhere (x0 : ℝ) : GoodGrowthAt Refute2105.rate x0 := by
  refine good_of_thin_line (A := 1) (c := -3) (k := 0) one_pos one_le_rate
    (fun s y => (rate_le_two s y).trans (by norm_num)) (fun s y h => ?_) (Or.inr fun v hv => ?_) x0
  · unfold Refute2105.rate
    exact if_neg fun e => h (by rw [e]; ring)
  · have h : Real.sqrt (2 * (1 + 1)) = 2 := by
      rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := hv.2
    rw [h] at this
    linarith

/-- The stationary-spike rate is good at every initial position. -/
theorem spike_rate_good_everywhere (x0 : ℝ) : GoodGrowthAt StationarySpike2105.rate x0 := by
  refine good_of_thin_line (A := 17) (c := 0) (k := 3) (by norm_num) (fun s y => ?_)
    (fun s y => ?_) (fun s y h => ?_) (Or.inl fun v hv => ?_) x0
  · unfold StationarySpike2105.rate
    split <;> norm_num
  · unfold StationarySpike2105.rate
    split <;> norm_num
  · unfold StationarySpike2105.rate
    exact if_neg fun e => h (by rw [e]; ring)
  · have h : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith [hv.1]

end
end AllStarts2105

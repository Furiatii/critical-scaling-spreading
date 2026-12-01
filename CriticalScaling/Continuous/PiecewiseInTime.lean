import CriticalScaling.Jumps.Periodic

/-! Rates that are continuous away from finitely many times in each window. This covers the
smooth rates of v3, which may jump at time zero, and rates that jump in time. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- Bounded between positive constants, and continuous at every point whose time lies outside
a finite exceptional set of the window. Values at the exceptional times are arbitrary. -/
def ContinuousOffTimes (r : Growth) (r0 R : ℝ) : Prop :=
  (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ r s y ∧ r s y ≤ R) ∧
  ∀ T : ℝ, 0 < T → ∃ S : Finset ℝ, ∀ s ∈ Icc (0 : ℝ) T, s ∉ S → ∀ y : ℝ,
    ContinuousWithinAt (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) (s, y)

/-- Continuous rates below and above `r`, equal except near the exceptional times. -/
lemma time_sandwich {r : Growth} {r0 R t : ℝ} (cr : ContinuousOffTimes r r0 R) (ht : 0 < t)
    (μ : ℝ) (hμ : 0 < μ) :
    ∃ (qm qp : Growth) (w : ℝ → ℝ),
      ContinuousOn (Function.uncurry qm) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (Function.uncurry qp) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      Measurable (Function.uncurry qm) ∧ Measurable (Function.uncurry qp) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ y, r0 ≤ qm s y ∧ qp s y ≤ R) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ y, qm s y ≤ r s y ∧ r s y ≤ qp s y) ∧
      (∀ s ∈ Icc (0 : ℝ) t, ∀ y, qp s y ≤ r s y + w s ∧ r s y ≤ qm s y + w s) ∧
      Integrable w volume ∧ (∀ s, 0 ≤ w s) ∧ (∫ s, w s) ≤ μ := by
  obtain ⟨hb, hc⟩ := cr
  have r0R : r0 ≤ R := le_trans (hb 0 le_rfl 0).1 (hb 0 le_rfl 0).2
  have D0 : 0 ≤ R - r0 := by linarith
  obtain ⟨S, hS⟩ := hc (t + 1) (by linarith)
  set N : ℝ := (S.card : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have den : 0 < 4 * (R - r0 + 1) * (N + 1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  set η : ℝ := min (1 / 4) (μ / (4 * (R - r0 + 1) * (N + 1))) with hη
  have η0 : 0 < η := lt_min (by norm_num) (div_pos hμ den)
  have η4 : η ≤ 1 / 4 := min_le_left _ _
  have ημ : η * (4 * (R - r0 + 1) * (N + 1)) ≤ μ :=
    (le_div_iff₀ den).mp (min_le_right _ _)
  set cl : ℝ → ℝ := fun z => max 0 (min 1 z) with hcl
  have cl0 : ∀ z, 0 ≤ cl z := fun z => le_max_left _ _
  have cl1 : ∀ z, cl z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  -- zero near every exceptional time, one away from them and from the end of the window
  set lam : ℝ → ℝ := fun s =>
    (∏ a ∈ S, cl (|s - a| / η - 1)) * cl ((t + 1 / 2 - s) * 4) with hlam
  have lam0 : ∀ s, 0 ≤ lam s := fun s =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => cl0 _) (cl0 _)
  have lam1 : ∀ s, lam s ≤ 1 := fun s =>
    mul_le_one₀ (Finset.prod_le_one (fun _ _ => cl0 _) fun _ _ => cl1 _) (cl0 _) (cl1 _)
  have clc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have lamc : Continuous lam := by
    refine Continuous.mul (continuous_finsetProd _ fun a _ => clc.comp ?_) (clc.comp ?_)
    · exact (((continuous_id.sub continuous_const).abs).div_const _).sub continuous_const
    · exact (continuous_const.sub continuous_id).mul continuous_const
  have near : ∀ s : ℝ, (∃ a ∈ S, |s - a| < η) → ∀ᶠ u in 𝓝 s, lam u = 0 := by
    rintro s ⟨a, ha, h⟩
    have open' : IsOpen {u : ℝ | |u - a| < η} :=
      isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
    filter_upwards [open'.mem_nhds h] with u hu
    have z : cl (|u - a| / η - 1) = 0 := by
      have : |u - a| / η - 1 ≤ 0 := by
        have : |u - a| / η ≤ 1 := (div_le_one η0).mpr (le_of_lt hu)
        linarith
      exact max_eq_left (le_trans (min_le_right _ _) this)
    simp only [hlam]
    rw [Finset.prod_eq_zero ha z, zero_mul]
  have late : ∀ s : ℝ, t + 1 / 2 < s → ∀ᶠ u in 𝓝 s, lam u = 0 := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have z : cl ((t + 1 / 2 - u) * 4) = 0 := by
      have : (t + 1 / 2 - u) * 4 ≤ 0 := by
        have : t + 1 / 2 < u := hu
        linarith
      exact max_eq_left (le_trans (min_le_right _ _) this)
    simp only [hlam]
    rw [z, mul_zero]
  clear_value lam
  -- blending with a constant gives a continuous rate
  have blend : ∀ c : ℝ, ContinuousOn
      (fun p : ℝ × ℝ => c + lam p.1 * (r p.1 p.2 - c))
      (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    intro c p hp
    have s0 : 0 ≤ p.1 := hp.1
    by_cases flat : ∀ᶠ u in 𝓝 p.1, lam u = 0
    · have ev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c = c + lam q.1 * (r q.1 q.2 - c) := by
        filter_upwards [(continuous_fst.tendsto p).eventually flat] with q hq
        rw [hq, zero_mul, add_zero]
      exact (continuousAt_const.congr ev).continuousWithinAt
    have inT : p.1 ∈ Icc (0 : ℝ) (t + 1) := by
      refine ⟨s0, ?_⟩
      by_contra h
      exact flat (late p.1 (by linarith [not_le.mp h]))
    have out : p.1 ∉ S := fun h =>
      flat (near p.1 ⟨p.1, h, by rw [sub_self, abs_zero]; exact η0⟩)
    have rc : ContinuousWithinAt (fun q : ℝ × ℝ => r q.1 q.2)
        (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) p := hS p.1 inT out p.2
    exact continuousWithinAt_const.add
      (((lamc.comp continuous_fst).continuousWithinAt).mul (rc.sub continuousWithinAt_const))
  -- extend to negative times by freezing the time at zero
  have ext : ∀ c : ℝ, Continuous
      (fun p : ℝ × ℝ => c + lam (max p.1 0) * (r (max p.1 0) p.2 - c)) := by
    intro c
    have m : Continuous fun p : ℝ × ℝ => (max p.1 0, p.2) :=
      (continuous_fst.max continuous_const).prodMk continuous_snd
    exact (blend c).comp_continuous m fun p =>
      Set.mk_mem_prod (mem_Ici.mpr (le_max_right p.1 0)) (mem_univ p.2)
  set qm : Growth := fun s y => r0 + lam (max s 0) * (r (max s 0) y - r0) with hqm
  set qp : Growth := fun s y => R + lam (max s 0) * (r (max s 0) y - R) with hqp
  set bad : Set ℝ := ⋃ a ∈ S, Ioo (a - 2 * η) (a + 2 * η) with hbad
  set w : ℝ → ℝ := bad.indicator fun _ => R - r0 with hw
  have badm : MeasurableSet bad :=
    Finset.measurableSet_biUnion S fun _ _ => measurableSet_Ioo
  have badv : volume bad ≤ ENNReal.ofReal (N * (4 * η)) := by
    refine le_trans (measure_biUnion_finset_le S _) ?_
    have each : ∀ a ∈ S, volume (Ioo (a - 2 * η) (a + 2 * η)) = ENNReal.ofReal (4 * η) := by
      intro a _
      rw [Real.volume_Ioo]; congr 1; ring
    rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul N0, hN, ENNReal.ofReal_natCast]
  have badf : volume bad ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top badv
  have wint : Integrable w volume := by
    rw [hw, integrable_indicator_iff badm]
    exact integrableOn_const badf
  have wnn : ∀ s, 0 ≤ w s := fun s => indicator_nonneg (fun _ _ => D0) _
  have wI : (∫ s, w s) ≤ μ := by
    rw [hw, integral_indicator_const _ badm, smul_eq_mul]
    have v : volume.real bad ≤ N * (4 * η) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top badv
      rwa [ENNReal.toReal_ofReal (mul_nonneg N0 (by linarith))] at this
    refine le_trans (mul_le_mul_of_nonneg_right v D0) ?_
    refine le_trans ?_ ημ
    have a : N * (R - r0) ≤ (N + 1) * (R - r0 + 1) :=
      mul_le_mul (by linarith) (by linarith) D0 (by linarith)
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * η by linarith)
    nlinarith only [this]
  have inside : ∀ s ∈ Icc (0 : ℝ) t, max s 0 = s := fun s hs => max_eq_left hs.1
  have full : ∀ s ∈ Icc (0 : ℝ) t, s ∉ bad → lam s = 1 := by
    intro s hs h
    have each : ∀ a ∈ S, cl (|s - a| / η - 1) = 1 := by
      intro a ha
      have far : 2 * η ≤ |s - a| := by
        by_contra c
        rw [not_le, abs_lt] at c
        exact h (mem_biUnion ha ⟨by linarith, by linarith⟩)
      have : 1 ≤ |s - a| / η - 1 := by
        have : 2 ≤ |s - a| / η := (le_div_iff₀ η0).mpr far
        linarith
      simp only [hcl]
      rw [min_eq_left this, max_eq_right zero_le_one]
    have last : cl ((t + 1 / 2 - s) * 4) = 1 := by
      have : 1 ≤ (t + 1 / 2 - s) * 4 := by linarith [hs.2]
      simp only [hcl]
      rw [min_eq_left this, max_eq_right zero_le_one]
    simp only [hlam]
    rw [Finset.prod_eq_one each, last, one_mul]
  refine ⟨qm, qp, w, (ext r0).continuousOn, (ext R).continuousOn,
    (ext r0).measurable, (ext R).measurable, fun s hs y => ?_, fun s hs y => ?_,
    fun s hs y => ?_, wint, wnn, wI⟩
  · have e : max s 0 = s := max_eq_left hs
    have b := hb s hs y
    simp only [hqm, hqp, e]
    constructor
    · have := mul_nonneg (lam0 s) (show 0 ≤ r s y - r0 by linarith)
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (lam0 s) (show r s y - R ≤ 0 by linarith)
      linarith
  · have b := hb s hs y
    simp only [hqm, hqp, max_eq_left hs]
    constructor
    · have := mul_le_of_le_one_left (show 0 ≤ r s y - r0 by linarith) (lam1 s)
      linarith
    · have := mul_le_of_le_one_left (show 0 ≤ R - r s y by linarith) (lam1 s)
      nlinarith only [this]
  · have b := hb s hs.1 y
    simp only [hqm, hqp, inside s hs]
    by_cases h : s ∈ bad
    · have e : w s = R - r0 := indicator_of_mem h _
      have a1 := mul_nonneg (lam0 s) (show 0 ≤ r s y - r0 by linarith)
      have a2 := mul_nonpos_of_nonneg_of_nonpos (lam0 s) (show r s y - R ≤ 0 by linarith)
      rw [e]
      constructor <;> linarith
    · have one := full s hs h
      have := wnn s
      rw [one]
      constructor <;> linarith

/-- Changing the rate by at most `w` changes the cost of any stretch by at most its integral. -/
lemma cost_compare {r q : Growth} {R t μ : ℝ} (ht : 0 < t)
    (hr : Measurable (Function.uncurry r)) (hq : Measurable (Function.uncurry q))
    (rb : ∀ s : ℝ, 0 ≤ s → ∀ y, |r s y| ≤ R) (qb : ∀ s : ℝ, 0 ≤ s → ∀ y, |q s y| ≤ R)
    {w : ℝ → ℝ} (wint : Integrable w volume) (wnn : ∀ s, 0 ≤ w s) (wI : (∫ s, w s) ≤ μ)
    (le : ∀ s ∈ Icc (0 : ℝ) t, ∀ y, q s y ≤ r s y + w s) (f : Path) (a b : ℝ)
    (a0 : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ t) :
    cost r t f b - cost r t f a ≤ cost q t f b - cost q t f a + μ := by
  have ir := integrand_integrable hr rb ht.le f
  have iq := integrand_integrable hq qb ht.le f
  have b0 : 0 ≤ b := le_trans a0 ab
  have at' : a ≤ t := le_trans ab bt
  have sub : ∀ r' : Growth, IntervalIntegrable (integrand r' t f) volume 0 t →
      ∀ c : ℝ, 0 ≤ c → c ≤ t → IntervalIntegrable (integrand r' t f) volume 0 c := by
    intro r' h c c0 ct
    refine h.mono_set ?_
    rw [uIcc_of_le c0, uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl ct
  have er : cost r t f b - cost r t f a = ∫ s in a..b, integrand r t f s :=
    intervalIntegral.integral_interval_sub_left (sub r ir b b0 bt) (sub r ir a a0 at')
  have eq : cost q t f b - cost q t f a = ∫ s in a..b, integrand q t f s :=
    intervalIntegral.integral_interval_sub_left (sub q iq b b0 bt) (sub q iq a a0 at')
  have rab : IntervalIntegrable (integrand r t f) volume a b :=
    (sub r ir a a0 at').symm.trans (sub r ir b b0 bt)
  have qab : IntervalIntegrable (integrand q t f) volume a b :=
    (sub q iq a a0 at').symm.trans (sub q iq b b0 bt)
  have wr : Integrable (fun s => w (t - s)) volume := wint.comp_sub_left t
  have wab : IntervalIntegrable (fun s => w (t - s)) volume a b := wr.intervalIntegrable
  have bound : (∫ s in a..b, w (t - s)) ≤ μ := by
    rw [intervalIntegral.integral_of_le ab]
    refine le_trans (setIntegral_le_integral wr (Eventually.of_forall fun s => wnn _)) ?_
    rw [integral_sub_left_eq_self w volume t]
    exact wI
  have mono : (∫ s in a..b, integrand r t f s)
      ≤ ∫ s in a..b, (integrand q t f s + w (t - s)) := by
    refine intervalIntegral.integral_mono_on ab rab (qab.add wab) fun s hs => ?_
    have mem : t - s ∈ Icc (0 : ℝ) t :=
      ⟨by linarith [hs.2], by linarith [le_trans a0 hs.1]⟩
    have := le (t - s) mem (f.pos s)
    unfold integrand
    linarith
  rw [intervalIntegral.integral_add qab wab] at mono
  rw [er, eq]
  linarith

theorem off_times_upper {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r))
    (r00 : 0 < r0) (cr : ContinuousOffTimes r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 : ℝ)
    (hc : (c0 : EReal) < cutoffValue r κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η := by
  have hb := cr.1
  have r0R : r0 ≤ R := le_trans (hb 0 le_rfl 0).1 (hb 0 le_rfl 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have rb : ∀ s : ℝ, 0 ≤ s → ∀ y, |r s y| ≤ R := fun s hs y =>
    abs_le.mpr ⟨by linarith [(hb s hs y).1], (hb s hs y).2⟩
  have rnn : ∀ s : ℝ, 0 ≤ s → ∀ y, 0 ≤ r s y ∧ r s y ≤ R := fun s hs y =>
    ⟨le_trans r00.le (hb s hs y).1, (hb s hs y).2⟩
  obtain ⟨c2, c02, c2v⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have c02' : c0 < c2 := EReal.coe_lt_coe_iff.mp c02
  have E0 : 0 ≤ 2 * (κ + t * R) := by
    have := mul_nonneg ht.le R0.le
    linarith
  obtain ⟨ℓ, ℓ0, conc⟩ := concentration ht hκ R0.le E0 hm rnn
  obtain ⟨δ, δpos, core⟩ := upper_core κ hκ t ht x c0 c2 c02' r0 R r00 r0R ℓ ℓ0 η hη
  refine ⟨δ, δpos, fun dt dx d0 dδ h0 hδd ν hν => ?_⟩
  set s0 : ℝ := min (dt * r0 ^ 2 / 64) (1 / 4) with hs0
  have s00 : 0 < s0 :=
    lt_min (div_pos (mul_pos d0 (pow_pos r00 2)) (by norm_num)) (by norm_num)
  set μ : ℝ := min (s0 * ℓ / 4) (min (κ / 16) ((c2 - c0) / 4)) with hμ
  have μ0 : 0 < μ :=
    lt_min (div_pos (mul_pos s00 ℓ0) (by norm_num)) (lt_min (by linarith) (by linarith))
  have μ1 : μ ≤ s0 * ℓ / 4 := min_le_left _ _
  have μ3 : μ ≤ κ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have μ4 : μ ≤ (c2 - c0) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨qm, qp, w, _, qpc, _, qpm, qb, order, gap, wint, wnn, wI⟩ :=
    time_sandwich cr ht μ μ0
  have qpb : ∀ s : ℝ, 0 ≤ s → ∀ y, r0 ≤ qp s y ∧ qp s y ≤ R := fun s hs y =>
    ⟨le_trans (qb s hs y).1 (le_trans (order s hs y).1 (order s hs y).2), (qb s hs y).2⟩
  have qpabs : ∀ s : ℝ, 0 ≤ s → ∀ y, |qp s y| ≤ R := fun s hs y =>
    abs_le.mpr ⟨by linarith [(qpb s hs y).1], (qpb s hs y).2⟩
  refine core qp qpm qpc qpb dt dx d0 dδ h0 hδd r
    (fun s hs y => ⟨(hb s hs y).1, (order s hs y).2⟩) ν hν
    (fun f f0 ft fE e eκ es ec weak final => ?_)
  have cmp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost r t f b - cost r t f a ≤ cost qp t f b - cost qp t f a + μ :=
    fun a b a0 ab bt =>
      cost_compare ht hm qpm rb qpabs wint wnn wI (fun s hs y => (gap s hs y).1) f a b a0 ab bt
  have weak' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost r t f b - cost r t f a ≤ κ + (e + μ) - s0 * (b - a) := by
    intro a b a0 ab bt
    have h1 := cmp a b a0 ab bt
    have h2 := weak a b a0 ab bt
    linarith
  have final' : ∀ s ∈ Icc (0 : ℝ) t, cost r t f s ≤ c0 + (e + μ) := by
    intro s hs
    have h1 := cmp 0 s le_rfl hs.1 hs.2
    have h2 := final s hs
    have z : ∀ (r' : Growth), cost r' t f 0 = 0 := fun r' => by simp [cost]
    rw [z, z, sub_zero, sub_zero] at h1
    linarith
  have es' : e < s0 * ℓ / 2 := es
  obtain ⟨u, u0, ut, viable, bound⟩ := conc f fE (e + μ) s0 (c0 + (e + μ)) s00.le
    (by linarith) (by linarith [mul_pos s00 ℓ0]) weak' final'
  have val := value_le ht.le (integrand_integrable hm rb ht.le) u (u0.trans f0)
    (ut.trans ft) viable bound
  have lt : c0 + (e + μ) < c2 := by linarith
  exact absurd (lt_of_lt_of_le c2v (le_trans val (EReal.coe_le_coe_iff.mpr lt.le)))
    (lt_irrefl _)

theorem off_times_lower {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r))
    (r00 : 0 < r0) (cr : ContinuousOffTimes r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue r κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η := by
  have hb := cr.1
  have r0R : r0 ≤ R := le_trans (hb 0 le_rfl 0).1 (hb 0 le_rfl 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have rb : ∀ s : ℝ, 0 ≤ s → ∀ y, |r s y| ≤ R := fun s hs y =>
    abs_le.mpr ⟨by linarith [(hb s hs y).1], (hb s hs y).2⟩
  have hi := integrand_integrable hm rb ht.le
  have below : cutoffValue r κ t x < (κ : EReal) := by
    rcases value_dichotomy hm rb hκ ht.le x with h | h
    · exact h
    · rw [h] at hc; exact absurd hc not_top_lt
  have nonneg : (0 : EReal) ≤ cutoffValue r κ t x := by
    have stop : IsStoppingRule t (fun _ => 0) :=
      ⟨fun _ => ⟨le_rfl, ht.le⟩, fun _ _ _ _ _ _ => rfl⟩
    unfold cutoffValue
    refine le_trans ?_ (le_sSup (show _ ∈ Set.range _ from ⟨⟨fun _ => 0, stop⟩, rfl⟩))
    refine le_sInf ?_
    rintro v ⟨z, _, _, _, rfl⟩
    simp [action]
  obtain ⟨c, cv, cc⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min hc below)
  have c0 : 0 < c := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt nonneg cv)
  have cc1 : c < c1 := EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le cc (min_le_left _ _))
  obtain ⟨f, f0, ft, viable, bound⟩ := viable_path ht.le hκ c0 hi cv
  have Fc : ContinuousOn (cost r t f) (Icc 0 t) := cost_continuous (hi f) ht.le
  obtain ⟨m, m0, mw⟩ : ∃ m > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost r t f b - cost r t f a ≤ κ - m := by
    set T : Set (ℝ × ℝ) := (Icc 0 t ×ˢ Icc 0 t) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} with hT
    have Tc : IsCompact T :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    have Tne : T.Nonempty := ⟨(0, 0), ⟨⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, ht.le⟩⟩, le_refl (0 : ℝ)⟩⟩
    have cont : ContinuousOn (fun p : ℝ × ℝ => cost r t f p.2 - cost r t f p.1) T :=
      (Fc.comp continuousOn_snd fun p hp => hp.1.2).sub
        (Fc.comp continuousOn_fst fun p hp => hp.1.1)
    obtain ⟨p, hp, max'⟩ := Tc.exists_isMaxOn Tne cont
    have strict : cost r t f p.2 - cost r t f p.1 < κ :=
      viable p.1 p.2 hp.1.1.1 hp.2 hp.1.2.2
    refine ⟨κ - (cost r t f p.2 - cost r t f p.1), by linarith, fun a b a0 ab bt => ?_⟩
    have mem : (a, b) ∈ T := ⟨⟨⟨a0, le_trans ab bt⟩, ⟨le_trans a0 ab, bt⟩⟩, ab⟩
    have := isMaxOn_iff.mp max' _ mem
    simp only at this
    linarith
  set μ : ℝ := min (m / 2) ((c1 - c) / 2) with hμ
  have μ0 : 0 < μ := lt_min (half_pos m0) (by linarith)
  have μm : μ ≤ m / 2 := min_le_left _ _
  have μc : μ ≤ (c1 - c) / 2 := min_le_right _ _
  obtain ⟨qm, qp, w, qmc, _, qmm, _, qb, order, gap, wint, wnn, wI⟩ :=
    time_sandwich cr ht μ μ0
  have qmb : ∀ s : ℝ, 0 ≤ s → ∀ y, r0 ≤ qm s y ∧ qm s y ≤ R := fun s hs y =>
    ⟨(qb s hs y).1, le_trans (order s hs y).1 (hb s hs y).2⟩
  have qmabs : ∀ s : ℝ, 0 ≤ s → ∀ y, |qm s y| ≤ R := fun s hs y =>
    abs_le.mpr ⟨by linarith [(qmb s hs y).1], (qmb s hs y).2⟩
  have cmp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost qm t f b - cost qm t f a ≤ cost r t f b - cost r t f a + μ :=
    fun a b a0 ab bt =>
      cost_compare ht qmm hm qmabs rb wint wnn wI (fun s hs y => (gap s hs y).2) f a b a0 ab bt
  have qviable : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost qm t f b - cost qm t f a < κ := by
    intro a b a0 ab bt
    have h1 := cmp a b a0 ab bt
    have h2 := mw a b a0 ab bt
    linarith
  have qbound : ∀ s ∈ Icc (0 : ℝ) t, cost qm t f s ≤ c + μ := by
    intro s hs
    have h1 := cmp 0 s le_rfl hs.1 hs.2
    have h2 := bound s hs
    have z : ∀ (r' : Growth), cost r' t f 0 = 0 := fun r' => by simp [cost]
    rw [z, z, sub_zero, sub_zero] at h1
    linarith
  have val := value_le ht.le (integrand_integrable qmm qmabs ht.le) f f0 ft qviable qbound
  have lt : cutoffValue qm κ t x < (c1 : EReal) :=
    lt_of_le_of_lt val (EReal.coe_lt_coe_iff.mpr (by linarith))
  have cq : ContinuousRate qm := ⟨qmc, r0, R, r00, qmb⟩
  obtain ⟨δ, δpos, low⟩ := lower_core qm qmm cq κ hκ t ht x c1 lt η hη
  exact ⟨δ, δpos, fun dt dx d0 dδ h0 hδd ν hν =>
    low dt dx d0 dδ h0 hδd ν hν r (fun s hs y => (order s hs y).1)⟩

/-- The formula for every rate continuous away from finitely many times. -/
theorem off_times_solution {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r))
    (r00 : 0 < r0) (cr : ContinuousOffTimes r r0 R) : Conclusion r :=
  conclusion_of_bounds r hm R
    (fun s hs y => abs_le.mpr ⟨by linarith [(cr.1 s hs y).1, (cr.1 s hs y).2], (cr.1 s hs y).2⟩)
    (fun κ hκ t ht x c0 hc η hη => off_times_upper hm r00 cr κ hκ t ht x c0 hc η hη)
    (fun κ hκ t ht x c1 hc η hη => off_times_lower hm r00 cr κ hκ t ht x c1 hc η hη)

/-- The smooth rates of v3, Definition 3: `C^1` for positive times only. -/
theorem smooth_v3_solution {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r))
    (r00 : 0 < r0) (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ r s y ∧ r s y ≤ R)
    (smooth : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :
    Conclusion r := by
  refine off_times_solution hm r00 ⟨hb, fun T _ => ⟨{0}, fun s hs h0 y => ?_⟩⟩
  have spos : 0 < s := lt_of_le_of_ne hs.1 fun e => h0 (by simp [← e])
  have nb : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s, y) :=
    prod_mem_nhds (Ioi_mem_nhds spos) univ_mem
  exact (smooth.continuousOn.continuousAt nb).continuousWithinAt


end

end Lip2105

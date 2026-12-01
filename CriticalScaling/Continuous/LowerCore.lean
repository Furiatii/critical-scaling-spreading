import CriticalScaling.Continuous.LowerBase
import CriticalScaling.Continuous.Concentrate
import CriticalScaling.Model.Rates

/-! The lower bound with the particle rate separated from a continuous rate below it. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

set_option maxHeartbeats 0 in
theorem lower_core (r : Growth) (hr : Measurable (Function.uncurry r))
    (cr : ContinuousRate r) (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue r κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ ρp : Growth, (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r s y ≤ ρp s y) →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw ρp ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η := by
  obtain ⟨hcont, r0, R, r00, hbounds⟩ := cr
  have r0R : r0 ≤ R := le_trans (hbounds 0 le_rfl 0).1 (hbounds 0 le_rfl 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R := by
    intro s hs y
    have := hbounds s hs y
    rw [abs_le]; constructor <;> linarith
  have hi : ∀ q : Path, IntervalIntegrable (integrand r t q) volume 0 t :=
    integrand_integrable hr hB ht.le
  -- a strictly viable path with cost below c1
  have below : cutoffValue r κ t x < (κ : EReal) := by
    rcases value_dichotomy hr hB hκ ht.le x with h | h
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
  obtain ⟨c2, hv2, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min hc below)
  have c2c1 : c2 < c1 := by
    have := lt_of_lt_of_le h2 (min_le_left _ _)
    exact_mod_cast this
  have c2κ : c2 < κ := by
    have := lt_of_lt_of_le h2 (min_le_right _ _)
    exact_mod_cast this
  have c20 : 0 < c2 := by
    have := lt_of_le_of_lt nonneg hv2
    exact_mod_cast this
  obtain ⟨z, z0, zt, viable, costc⟩ := viable_path ht.le hκ c20 hi hv2
  set F : ℝ → ℝ := cost r t z with hF
  have Fc : ContinuousOn F (Icc 0 t) := cost_continuous (hi z) ht.le
  have F0 : F 0 = 0 := by simp [hF, cost]
  obtain ⟨Mw, Mwκ, hMw⟩ : ∃ Mw < κ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → F b - F a ≤ Mw := by
    set W : Set (ℝ × ℝ) := (Icc 0 t ×ˢ Icc 0 t) ∩ {p | p.1 ≤ p.2} with hW
    have Wc : IsCompact W :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    have Wne : W.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, ht.le⟩⟩, le_refl (0 : ℝ)⟩
    have cont : ContinuousOn (fun p : ℝ × ℝ => F p.2 - F p.1) W :=
      (Fc.comp continuousOn_snd fun p hp => hp.1.2).sub
        (Fc.comp continuousOn_fst fun p hp => hp.1.1)
    obtain ⟨p, hp, hmax⟩ := Wc.exists_isMaxOn Wne cont
    refine ⟨F p.2 - F p.1, viable p.1 p.2 hp.1.1.1 hp.2 hp.1.2.2, fun a b a0 ab bt => ?_⟩
    exact hmax (show (a, b) ∈ W from ⟨⟨⟨a0, le_trans ab bt⟩, ⟨le_trans a0 ab, bt⟩⟩, ab⟩)
  set μ : ℝ := min (min ((κ - Mw) / 5) ((c1 - c2) / 10)) (κ / 10) with hμdef
  have μ0 : 0 < μ :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have μw : 5 * μ ≤ κ - Mw := by
    have : μ ≤ (κ - Mw) / 5 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have μc : 10 * μ ≤ c1 - c2 := by
    have : μ ≤ (c1 - c2) / 10 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have μκ : 10 * μ ≤ κ := by
    have : μ ≤ κ / 10 := min_le_right _ _
    linarith
  set e : ℝ := min (r0 / 2) (μ / (4 * t)) with hedef
  have e0 : 0 < e := lt_min (by linarith) (div_pos μ0 (by linarith))
  have er : e ≤ r0 / 2 := min_le_left _ _
  have te : 4 * t * e ≤ μ := by
    have := (le_div_iff₀ (show (0 : ℝ) < 4 * t by linarith)).mp
      (show e ≤ μ / (4 * t) from min_le_right _ _)
    linarith
  -- continuity of the path
  have zc : ContinuousOn z.pos (Icc 0 t) := by
    have vint : IntegrableOn z.velocity (Icc 0 t) :=
      (z.locallySquareIntegrable t ht.le).integrable (by norm_num)
    have cont : ContinuousOn (fun s => z.pos 0 + ∫ u in (0 : ℝ)..s, z.velocity u) (Icc 0 t) := by
      refine continuousOn_const.add ?_
      have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t)
        (f := z.velocity) (μ := volume) (by rwa [uIcc_of_le ht.le])
      rwa [uIcc_of_le ht.le] at this
    exact cont.congr fun s hs => z.primitive s hs.1
  obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn zc
  set Bx : ℝ := |Bz| + 2 with hBx
  have zbox : ∀ u ∈ Icc (0 : ℝ) t, |z.pos u| ≤ Bx - 2 := by
    intro u hu
    have := hBz u hu
    rw [Real.norm_eq_abs] at this
    rw [hBx]; linarith [le_abs_self Bz]
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ > 0, ∀ s ∈ Icc (0 : ℝ) t, ∀ s' ∈ Icc (0 : ℝ) t,
      ∀ y : ℝ, |y| ≤ Bx → |s - s'| ≤ θ → |r s y - r s' y| ≤ e / 4 := by
    have compact : IsCompact (Icc (0 : ℝ) t ×ˢ Icc (-Bx) Bx) :=
      isCompact_Icc.prod isCompact_Icc
    have uc := compact.uniformContinuousOn_of_continuous
      (hcont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    obtain ⟨θ, θ0, hθ⟩ := Metric.uniformContinuousOn_iff_le.mp uc (e / 4) (by linarith)
    refine ⟨θ, θ0, fun s hs s' hs' y hy hss => ?_⟩
    have := hθ (s, y) ⟨hs, abs_le.mp hy⟩ (s', y) ⟨hs', abs_le.mp hy⟩ (by
      rw [Prod.dist_eq]
      simpa [Real.dist_eq] using hss)
    simpa [Function.uncurry, Real.dist_eq] using this
  obtain ⟨θx, θx0, hθx⟩ : ∃ θx > 0, ∀ s ∈ Icc (0 : ℝ) t, ∀ y y' : ℝ,
      |y| ≤ Bx → |y'| ≤ Bx → |y - y'| ≤ θx → |r s y - r s y'| ≤ e / 4 := by
    have compact : IsCompact (Icc (0 : ℝ) t ×ˢ Icc (-Bx) Bx) :=
      isCompact_Icc.prod isCompact_Icc
    have uc := compact.uniformContinuousOn_of_continuous
      (hcont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    obtain ⟨θ, θ0, hθ⟩ := Metric.uniformContinuousOn_iff_le.mp uc (e / 4) (by linarith)
    refine ⟨θ, θ0, fun s hs y y' hy hy' hyy => ?_⟩
    have := hθ (s, y) ⟨hs, abs_le.mp hy⟩ (s, y') ⟨hs, abs_le.mp hy'⟩ (by
      rw [Prod.dist_eq]
      simpa [Real.dist_eq] using hyy)
    simpa [Function.uncurry, Real.dist_eq] using this
  set zeta : ℝ := min (θx / 2) (1 / 4) with hzeta
  have zeta0 : 0 < zeta := lt_min (half_pos θx0) (by norm_num)
  have zetaθ : 2 * zeta ≤ θx := by
    have : zeta ≤ θx / 2 := min_le_left _ _
    linarith
  obtain ⟨θz, θz0, hθz⟩ : ∃ θz > 0, ∀ u ∈ Icc (0 : ℝ) t, ∀ u' ∈ Icc (0 : ℝ) t,
      |u - u'| ≤ θz → |z.pos u - z.pos u'| ≤ zeta := by
    have uc := isCompact_Icc.uniformContinuousOn_of_continuous zc
    obtain ⟨θ, θ0, hθ⟩ := Metric.uniformContinuousOn_iff_le.mp uc zeta zeta0
    exact ⟨θ, θ0, fun u hu u' hu' h => by
      simpa [Real.dist_eq] using hθ u hu u' hu' (by simpa [Real.dist_eq] using h)⟩
  obtain ⟨θF, θF0, hθF⟩ : ∃ θF > 0, ∀ u ∈ Icc (0 : ℝ) t, ∀ u' ∈ Icc (0 : ℝ) t,
      |u - u'| ≤ θF → |F u - F u'| ≤ μ / 16 := by
    have uc := isCompact_Icc.uniformContinuousOn_of_continuous Fc
    obtain ⟨θ, θ0, hθ⟩ := Metric.uniformContinuousOn_iff_le.mp uc (μ / 16) (by linarith)
    exact ⟨θ, θ0, fun u hu u' hu' h => by
      simpa [Real.dist_eq] using hθ u hu u' hu' (by simpa [Real.dist_eq] using h)⟩
  -- the blocks
  obtain ⟨P, P1, τθ, τz, τF, τR⟩ : ∃ P : ℕ, 1 ≤ P ∧ t / P ≤ θ / 2 ∧ t / P ≤ θz ∧
      t / P ≤ θF ∧ t / P * (2 * R + 1) ≤ μ / 16 := by
    have τ0 : Tendsto (fun P : ℕ => t / (P : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (tendsto_const_nhds (x := t)).div_atTop tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_ge_atTop 1] with P hP
        have : (0 : ℝ) < P := by exact_mod_cast hP
        exact div_pos ht this
    have c : 0 < min (min (θ / 2) θz) (min θF (μ / 16 / (2 * R + 1))) :=
      lt_min (lt_min (by linarith) θz0)
        (lt_min θF0 (div_pos (by linarith) (by linarith)))
    obtain ⟨P, hP⟩ := ((τ0.eventually (ev_le c)).and (eventually_ge_atTop 1)).exists
    have a := hP.1.2
    refine ⟨P, hP.2, le_trans a (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans a (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans a (le_trans (min_le_right _ _) (min_le_left _ _)), ?_⟩
    exact (le_div_iff₀ (by linarith)).mp
      (le_trans a (le_trans (min_le_right _ _) (min_le_right _ _)))
  set τ : ℝ := t / P with hτdef
  have Pr : (0 : ℝ) < P := by exact_mod_cast P1
  have τ0 : 0 < τ := div_pos ht Pr
  have Pτ : (P : ℝ) * τ = t := by rw [hτdef]; field_simp
  have blocktime : ∀ p : ℕ, p ≤ P → (p : ℝ) * τ ∈ Icc (0 : ℝ) t := by
    intro p hp
    refine ⟨by positivity, ?_⟩
    rw [← Pτ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) τ0.le
  have back : ∀ p : ℕ, p ≤ P → t - (p : ℝ) * τ ∈ Icc (0 : ℝ) t := by
    intro p hp
    have := blocktime p hp
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set f : ℕ → ℝ := fun p => z.pos (t - p * τ) with hf
  have f0 : f 0 = 0 := by simp [hf, zt]
  have fP : f P = x := by simp [hf, Pτ, z0]
  have Δsmall : ∀ p < P, |f (p + 1) - f p| ≤ zeta := by
    intro p hp
    refine hθz _ (back (p + 1) hp) _ (back p hp.le) ?_
    have : t - ((p + 1 : ℕ) : ℝ) * τ - (t - (p : ℝ) * τ) = -τ := by push_cast; ring
    rw [this, abs_neg, abs_of_pos τ0]; exact τz
  set rlow : ℕ → ℝ := fun p => r (p * τ) (f p) - e / 2 with hrlow
  have rlowb : ∀ p < P, 3 * r0 / 4 ≤ rlow p ∧ rlow p ≤ R := by
    intro p hp
    have b := hbounds _ (blocktime p hp.le).1 (f p)
    constructor
    · simp only [hrlow]; linarith [b.1]
    · simp only [hrlow]; linarith [b.2, e0]
  set Γ : ℕ → ℝ := fun p => rlow p - e - ((f (p + 1) - f p) / τ) ^ 2 / 2 with hΓ
  have blockfacts : ∀ p < P,
      -(F (t - p * τ) - F (t - (p + 1 : ℕ) * τ)) - 2 * τ * e ≤ τ * Γ p ∧
        |τ * Γ p| ≤ μ / 4 := by
    intro p hp
    set a := t - ((p + 1 : ℕ) : ℝ) * τ with ha
    set b := t - (p : ℝ) * τ with hb
    have am := back (p + 1) hp
    have bm := back p hp.le
    rw [← ha] at am
    rw [← hb] at bm
    have ab : a ≤ b := by rw [ha, hb]; push_cast; linarith
    have len : b - a = τ := by rw [ha, hb]; push_cast; ring
    have vint : IntervalIntegrable z.velocity volume a b :=
      (velocity_integrable z am.1).symm.trans (velocity_integrable z bm.1)
    have sqint : IntervalIntegrable (fun u => (z.velocity u) ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ab]
      have whole : IntegrableOn (fun u => (z.velocity u) ^ 2) (Icc 0 t) :=
        (z.locallySquareIntegrable t ht.le).integrable_sq
      exact whole.mono_set (Icc_subset_Icc am.1 bm.2)
    have iab : IntervalIntegrable (integrand r t z) volume a b := by
      refine (hi z).mono_set ?_
      rw [uIcc_of_le ab, uIcc_of_le ht.le]
      exact Icc_subset_Icc am.1 bm.2
    have disp : (∫ u in a..b, z.velocity u) = f p - f (p + 1) := by
      have h := intervalIntegral.integral_interval_sub_left
        (velocity_integrable z bm.1) (velocity_integrable z am.1)
      have p1 := z.primitive b bm.1
      have p2 := z.primitive a am.1
      simp only [hf, ← ha, ← hb]
      linarith
    set Δ := f p - f (p + 1) with hΔ
    have cauchy : Δ ^ 2 / τ ≤ ∫ u in a..b, (z.velocity u) ^ 2 := by
      set m := Δ / τ with hm
      have nn : 0 ≤ ∫ u in a..b, ((z.velocity u) ^ 2 - 2 * m * z.velocity u + m ^ 2) :=
        intervalIntegral.integral_nonneg ab fun u _ => by
          nlinarith only [sq_nonneg (z.velocity u - m)]
      rw [intervalIntegral.integral_add (sqint.sub (vint.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub sqint (vint.const_mul _),
        intervalIntegral.integral_const_mul, disp, intervalIntegral.integral_const,
        smul_eq_mul, len] at nn
      have e1 : 2 * m * Δ - τ * m ^ 2 = Δ ^ 2 / τ := by rw [hm]; field_simp; ring
      linarith
    have growthint : IntervalIntegrable (fun u => r (t - u) (z.pos u)) volume a b := by
      have : (fun u => r (t - u) (z.pos u))
          = fun u => (z.velocity u) ^ 2 / 2 - integrand r t z u := by
        funext u; unfold integrand; ring
      rw [this]
      exact (sqint.div_const 2).sub iab
    set rp := r (p * τ) (f p) with hrp
    have upper : (∫ u in a..b, r (t - u) (z.pos u)) ≤ τ * (rp + e / 2) := by
      have pt : ∀ u ∈ Icc a b, r (t - u) (z.pos u) ≤ rp + e / 2 := by
        intro u hu
        have um : u ∈ Icc (0 : ℝ) t := ⟨le_trans am.1 hu.1, le_trans hu.2 bm.2⟩
        have tu : t - u ∈ Icc (0 : ℝ) t := ⟨by linarith [um.2], by linarith [um.1]⟩
        have near : |(t - u) - p * τ| ≤ θ := by
          have e' : (t - u) - p * τ = b - u := by rw [hb]; ring
          rw [e', abs_of_nonneg (by linarith [hu.2])]
          have : b - u ≤ τ := by linarith [hu.1]
          linarith
        have box : |z.pos u| ≤ Bx := by linarith [zbox u um]
        have time := hθ (t - u) tu (p * τ) (blocktime p hp.le) (z.pos u) box near
        have close : |z.pos u - f p| ≤ zeta := by
          refine hθz u um b bm ?_
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
          have : b - u ≤ τ := by linarith [hu.1]
          linarith
        have fb : |f p| ≤ Bx := by
          have : |f p| ≤ Bx - 2 := zbox b bm
          linarith
        have space := hθx _ (blocktime p hp.le) (z.pos u) (f p) box fb
          (le_trans close (by linarith [zeta0]))
        have t1 := (abs_le.mp time).2
        have s1 := (abs_le.mp space).2
        linarith
      have := intervalIntegral.integral_mono_on ab growthint
        (intervalIntegrable_const (c := rp + e / 2)) pt
      rwa [intervalIntegral.integral_const, smul_eq_mul, len] at this
    have diff : F b - F a
        = (∫ u in a..b, (z.velocity u) ^ 2) / 2 - ∫ u in a..b, r (t - u) (z.pos u) := by
      rw [hF, ← action_eq (hi z) am bm]
      unfold action
      rw [intervalIntegral.integral_sub (sqint.div_const 2) growthint,
        intervalIntegral.integral_div]
    have kin : Δ ^ 2 / (2 * τ) ≤ F b - F a + τ * (rp + e / 2) := by
      have : Δ ^ 2 / (2 * τ) = Δ ^ 2 / τ / 2 := by field_simp
      rw [this, diff]; linarith
    have q : τ * (((f (p + 1) - f p) / τ) ^ 2 / 2) = Δ ^ 2 / (2 * τ) := by
      rw [hΔ]; field_simp; ring
    have val : τ * Γ p = τ * rp - τ * (3 * e / 2) - Δ ^ 2 / (2 * τ) := by
      rw [← q]; simp only [hΓ, hrlow, ← hrp]; ring
    constructor
    · rw [val]
      have : 0 ≤ τ * e := mul_nonneg τ0.le e0.le
      nlinarith only [kin, this]
    · have rb := hbounds _ (blocktime p hp.le).1 (f p)
      rw [← hrp] at rb
      have Fsmall : F b - F a ≤ μ / 16 := by
        have := hθF b bm a am (by rw [len, abs_of_pos τ0]; exact τF)
        exact (abs_le.mp this).2
      have eR : e ≤ R := by linarith
      have small1 : τ * (rp + e / 2) ≤ μ / 16 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ τ0.le) τR
        linarith [rb.2]
      have kin' : Δ ^ 2 / (2 * τ) ≤ μ / 8 := by linarith
      have kin0 : 0 ≤ Δ ^ 2 / (2 * τ) := by positivity
      have g1 : |τ * rp - τ * (3 * e / 2)| ≤ μ / 16 := by
        have a1 : |rp - 3 * e / 2| ≤ 2 * R + 1 := by
          rw [abs_le]
          constructor <;> linarith [rb.1, rb.2, e0, r00]
        rw [← mul_sub, abs_mul, abs_of_pos τ0]
        exact le_trans (mul_le_mul_of_nonneg_left a1 τ0.le) τR
      have g2 := abs_le.mp g1
      rw [val, abs_le]
      constructor <;> linarith [g2.1, g2.2]
  -- the mesh
  set Q : ℝ := ∑ p ∈ Finset.range P, |(f (p + 1) - f p) / τ| with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have qQ : ∀ p < P, |(f (p + 1) - f p) / τ| ≤ Q := fun p hp =>
    Finset.single_le_sum (f := fun p => |(f (p + 1) - f p) / τ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hp)
  set δ : ℝ := min (min (1 / (R + 1)) (e / (2 * (R ^ 2 + 1))))
    (min (1 / 2) (e / (24 * (Q + 1)))) with hδdef
  have δ0 : 0 < δ :=
    lt_min (lt_min (div_pos one_pos (by linarith))
        (div_pos e0 (by positivity)))
      (lt_min (by norm_num) (div_pos e0 (by linarith)))
  refine ⟨δ, δ0, fun d h d0 dδ h0 hδd ν hν ρp hρp => ?_⟩
  have dR : d ≤ 1 / (R + 1) :=
    le_trans dδ.le (le_trans (min_le_left _ _) (min_le_left _ _))
  have dR2 : d * R ^ 2 / 2 ≤ e / 4 := by
    have a : d * (2 * (R ^ 2 + 1)) ≤ e :=
      (le_div_iff₀ (by positivity)).mp
        (le_trans dδ.le (le_trans (min_le_left _ _) (min_le_right _ _)))
    nlinarith only [a, d0]
  set s : ℝ := 3 * h / (2 * d) with hs
  have s0 : 0 ≤ s := by positivity
  have hd' : h / d < δ := (div_lt_iff₀ d0).mpr hδd
  have s32 : s = 3 / 2 * (h / d) := by rw [hs]; ring
  have s1 : s ≤ 1 := by
    have : h / d ≤ 1 / 2 :=
      le_trans hd'.le (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have sQ : s * (Q + 1) ≤ e / 16 := by
    have a : h / d * (24 * (Q + 1)) ≤ e :=
      (le_div_iff₀ (by linarith)).mp
        (le_trans hd'.le (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [s32]; nlinarith only [a]
  set ξ : ℝ := min (d * e / 24) (1 / 6) with hξ
  have ξ0 : 0 < ξ := lt_min (div_pos (mul_pos d0 e0) (by norm_num)) (by norm_num)
  have ξ6 : ξ ≤ 1 / 6 := min_le_right _ _
  have ξd : 24 * ξ ≤ d * e := by
    have : ξ ≤ d * e / 24 := min_le_left _ _
    linarith
  set mL : ℕ → ℝ := fun p => 1 + (rlow p - e / 4) * d with hmL
  have rlowe : ∀ p < P, 0 ≤ rlow p - e / 4 := by
    intro p hp; linarith [(rlowb p hp).1]
  have mL1 : ∀ p < P, 1 ≤ mL p := by
    intro p hp
    have := mul_nonneg (rlowe p hp) d0.le
    simp only [hmL]; linarith
  set Λ : ℕ → ℝ := fun p => (1 - 3 * ξ) * mL p with hΛ
  have Λpos : ∀ p < P, 0 < Λ p := by
    intro p hp
    exact mul_pos (by linarith) (lt_of_lt_of_le one_pos (mL1 p hp))
  have logΛ : ∀ p < P, d * (rlow p - 3 * e / 4) ≤ Real.log (Λ p) := by
    intro p hp
    have m0 : 0 < mL p := lt_of_lt_of_le one_pos (mL1 p hp)
    simp only [hΛ]
    rw [Real.log_mul (by linarith : (1 - 3 * ξ) ≠ 0) m0.ne']
    have a := log_one_sub_lower (y := 3 * ξ) (by linarith) (by linarith)
    set y := (rlow p - e / 4) * d with hy
    have y0 : 0 ≤ y := mul_nonneg (rlowe p hp) d0.le
    have b := log_one_add_lower y0
    have mLy : mL p = 1 + y := rfl
    rw [← mLy] at b
    have yR : y ≤ d * R := by
      rw [hy, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [(rlowb p hp).2, e0]) d0.le
    have y2 : y ^ 2 / 2 ≤ d * (d * R ^ 2 / 2) := by
      have := pow_le_pow_left₀ y0 yR 2
      nlinarith only [this]
    have y3 : d * (d * R ^ 2 / 2) ≤ d * (e / 4) := mul_le_mul_of_nonneg_left dR2 d0.le
    have e' : d * (rlow p - 3 * e / 4) = y - d * e / 4 - d * e / 4 := by rw [hy]; ring
    linarith
  have Λ1 : ∀ p < P, 1 ≤ Λ p := by
    intro p hp
    have a : 0 ≤ d * (rlow p - 3 * e / 4) :=
      mul_nonneg d0.le (by linarith [(rlowb p hp).1])
    exact (Real.log_nonneg_iff (Λpos p hp)).mp (le_trans a (logΛ p hp))
  -- truncated offspring
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ p < P, ∀ b : ℝ, rlow p ≤ b →
      ENNReal.ofReal (mL p) ≤ ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν b k := by
    have each : ∀ p : ℕ, ∃ L : ℕ, p < P → ∀ b : ℝ, rlow p ≤ b →
        ENNReal.ofReal (mL p) ≤ ∑' k : ℕ, ((min k L : ℕ) : ℝ≥0∞) * ν b k := by
      intro p
      by_cases hp : p < P
      · have rp : 0 < rlow p := by linarith [(rlowb p hp).1]
        have lt : mL p < 1 + rlow p * d := by
          have : 0 < e / 4 * d := mul_pos (by linarith) d0
          simp only [hmL]; nlinarith only [this]
        obtain ⟨L, hL⟩ := truncation hν rp (le_trans zero_le_one (mL1 p hp)) lt
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun c => absurd c hp⟩
    choose Lf hLf using each
    refine ⟨∑ p ∈ Finset.range P, Lf p, fun p hp b hb => le_trans (hLf p hp b hb) ?_⟩
    refine ENNReal.tsum_le_tsum fun k => mul_le_mul_left ?_ _
    exact_mod_cast min_le_min_left k
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hp))
  -- the length of a sub-block
  set C : ℝ := 6 * Real.sqrt (2 * Real.pi * d) / h with hC
  have C0 : 0 < C := by
    have : 0 < Real.sqrt (2 * Real.pi * d) := Real.sqrt_pos.mpr (by positivity)
    rw [hC]; positivity
  obtain ⟨m, m1, hm⟩ := long_block C0 (show 0 < d * e / 16 by positivity)
  have mr : (0 : ℝ) < m := by exact_mod_cast m1
  have prefactor : -(m * d * e / 16)
      ≤ Real.log (m * h / Real.sqrt (2 * Real.pi * (m * d)) / (2 * (2 * m + 1))) := by
    have sq : 0 < Real.sqrt (2 * Real.pi * (m * d)) := Real.sqrt_pos.mpr (by positivity)
    set X := m * h / Real.sqrt (2 * Real.pi * (m * d)) / (2 * (2 * m + 1)) with hX
    have X0 : 0 < X := by rw [hX]; positivity
    have bound : X⁻¹ ≤ C * m := by
      have e1 : X⁻¹ = Real.sqrt (2 * Real.pi * (m * d)) * (2 * (2 * m + 1)) / (m * h) := by
        rw [hX]; field_simp
      have e2 : Real.sqrt (2 * Real.pi * (m * d))
          = Real.sqrt (2 * Real.pi * d) * Real.sqrt m := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have sm : Real.sqrt m ≤ m := by
        have m1r : (1 : ℝ) ≤ m := by exact_mod_cast m1
        rw [Real.sqrt_le_left mr.le]; nlinarith only [m1r]
      have six : 2 * (2 * (m : ℝ) + 1) ≤ 6 * m := by
        have m1r : (1 : ℝ) ≤ m := by exact_mod_cast m1
        linarith
      rw [e1, div_le_iff₀ (mul_pos mr h0)]
      have rhs : C * m * (m * h) = Real.sqrt (2 * Real.pi * d) * (m : ℝ) * (6 * m) := by
        rw [hC]; field_simp
      rw [rhs, e2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left sm (Real.sqrt_nonneg _)) six
        (by positivity) (mul_nonneg (Real.sqrt_nonneg _) mr.le)
    have lg := Real.log_le_log (inv_pos.mpr X0) bound
    rw [Real.log_inv] at lg
    have e' : d * e / 16 * m = m * d * e / 16 := by ring
    linarith
  -- the truncation window of the jumps
  set Dmax : ℝ := m * (2 * d * (Q + 1) + h) with hDmax
  obtain ⟨w, wbig, wsmall⟩ : ∃ w : ℕ, 2 * d * (Q + 1) + 2 * h ≤ w * h ∧
      (m : ℝ≥0∞) * longMass d h w ≤ ENNReal.ofReal (glow d h m Dmax / 2) := by
    have g := glow_pos h0 d0 m1 Dmax
    have pos : 0 < ENNReal.ofReal (glow d h m Dmax / 2 / m) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨w, hw, hl⟩ := longMass_small d h pos ⌈(2 * d * (Q + 1) + 2 * h) / h⌉₊
    refine ⟨w, ?_, ?_⟩
    · have a : (2 * d * (Q + 1) + 2 * h) / h ≤ w :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hw)
      exact (div_le_iff₀ h0).mp a
    · refine le_trans (mul_le_mul_right hl _) (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; field_simp
  -- constants over the finitely many offsets
  set offsets : Finset (ℕ × ℤ) := (Finset.range (2 * m + 1)).biUnion
    (fun s => (Finset.Icc (-((s * w : ℕ) : ℤ)) (s * w : ℕ)).image (fun j => (s, j))) with hoff
  have memoff : ∀ (s : ℕ) (j : ℤ), s ≤ 2 * m → |j| ≤ ((s * w : ℕ) : ℤ) → (s, j) ∈ offsets := by
    intro s j hs hj
    rw [hoff, Finset.mem_biUnion]
    exact ⟨s, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr (abs_le.mp hj), rfl⟩⟩
  obtain ⟨cmin, cmin0, hcmin⟩ : ∃ cmin > 0, ∀ (s : ℕ) (j : ℤ), s ≤ 2 * m →
      |j| ≤ ((s * w : ℕ) : ℤ) → cmin ≤ tconv d h w s j := by
    have ne : offsets.Nonempty := ⟨(0, 0), memoff 0 0 (Nat.zero_le _) (by simp)⟩
    obtain ⟨q, hq, hmin⟩ := offsets.exists_min_image (fun q => tconv d h w q.1 q.2) ne
    have qpos : 0 < tconv d h w q.1 q.2 := by
      rw [hoff, Finset.mem_biUnion] at hq
      obtain ⟨s, _, hs⟩ := hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact tconv_pos h0 d0 w s j (abs_le.mpr (Finset.mem_Icc.mp hj))
    exact ⟨_, qpos, fun s j hs hj => hmin (s, j) (memoff s j hs hj)⟩
  set Cmax : ℝ := ∑ q ∈ offsets, tconv d h w q.1 q.2 with hCmax
  have Cmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ => tconv_nonneg _ _ _ _ _
  have hCmax' : ∀ (s : ℕ) (j : ℤ), s ≤ 2 * m → |j| ≤ ((s * w : ℕ) : ℤ) →
      tconv d h w s j ≤ Cmax := fun s j hs hj =>
    Finset.single_le_sum (f := fun q => tconv d h w q.1 q.2)
      (fun _ _ => tconv_nonneg _ _ _ _ _) (memoff s j hs hj)
  set Λmax : ℝ := 1 + ∑ p ∈ Finset.range P, Λ p with hΛmax
  set mLmax : ℝ := ∑ p ∈ Finset.range P, mL p with hmLmax
  have Λle : ∀ p < P, Λ p ≤ Λmax := by
    intro p hp
    have := Finset.single_le_sum (f := Λ)
      (fun q hq => (Λpos q (Finset.mem_range.mp hq)).le) (Finset.mem_range.mpr hp)
    linarith
  have Λmax1 : 1 ≤ Λmax := by
    have : 0 ≤ ∑ p ∈ Finset.range P, Λ p :=
      Finset.sum_nonneg fun q hq => (Λpos q (Finset.mem_range.mp hq)).le
    linarith
  have mLle : ∀ p < P, mL p ≤ mLmax := fun p hp =>
    Finset.single_le_sum (f := mL)
      (fun q hq => le_trans zero_le_one (mL1 q (Finset.mem_range.mp hq)))
      (Finset.mem_range.mpr hp)
  have mLmax0 : 0 ≤ mLmax :=
    Finset.sum_nonneg fun q hq => le_trans zero_le_one (mL1 q (Finset.mem_range.mp hq))
  set Big : ℝ := max (2 / cmin) (max (1 / (ξ * cmin))
    (mLmax * Λmax ^ (2 * m) * Cmax + 1)) with hBig
  set N0 : ℕ := 4 * m * w + 1 with hN0
  set U : ℝ := N0 * (L + 1) / ξ ^ 2 * (t / d) with hU
  have U0 : 0 ≤ U := by rw [hU]; positivity
  set θm : ℝ := min (min 1 (e / (32 * (Q + 1) ^ 2))) (1 / P) with hθm
  have θm0 : 0 < θm :=
    lt_min (lt_min one_pos (div_pos e0 (by positivity))) (div_pos one_pos Pr)
  set wid : ℝ := 2 * m * w * h + m * h with hwid
  have wid0 : 0 < wid := by
    have : (0 : ℝ) < m * h := mul_pos mr h0
    have : (0 : ℝ) ≤ 2 * m * w * h := by positivity
    rw [hwid]; linarith
  -- everything that holds for small ε
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ θm * τ / (2 * (m * d)) :=
    ev_le (div_pos (mul_pos θm0 τ0) (by positivity))
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ zeta / wid := ev_le (div_pos zeta0 wid0)
  have ev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Big ≤ Real.exp (μ / ε) := by
    have t1 : Tendsto (fun ε : ℝ => μ / ε) (𝓝[>] 0) atTop := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop μ0
    exact (Real.tendsto_exp_atTop.comp t1).eventually_ge_atTop Big
  have ev4 := ev_poly U 0 U0 le_rfl (show 0 < μ / 2 by linarith)
  have ev5 := ev_exp_small 1 (z := μ / 2) (by linarith) hη
  filter_upwards [(eps_tendsto hκ).eventually ev1, (eps_tendsto hκ).eventually ev2,
    (eps_tendsto hκ).eventually ev3, (eps_tendsto hκ).eventually ev4,
    (eps_tendsto hκ).eventually ev5, eventually_ge_atTop 2] with K g1 g2 g3 g4 g5 hK
  have K1 : (1 : ℝ) < K := by exact_mod_cast hK
  have Kpos : (0 : ℝ) < K := lt_trans one_pos K1
  set ε := κ / Real.log K with hε
  have ε0 : 0 < ε := g1.1
  have KE : (K : ℝ) = Real.exp (κ / ε) := by
    have : κ / ε = Real.log K := by
      rw [hε]; field_simp
    rw [this, Real.exp_log Kpos]
  set Pm := tapeLaw ρp ν ε d h with hPm
  have εd : 0 < ε * d := mul_pos ε0 d0
  set S : ℝ := ε * m * d with hSdef
  have S0 : 0 < S := by rw [hSdef]; positivity
  set θr : ℝ := 2 * S / τ with hθr
  have θr0 : 0 < θr := div_pos (by linarith) τ0
  have θrm : θr ≤ θm := by
    have a := (le_div_iff₀ (show (0 : ℝ) < 2 * (m * d) by positivity)).mp g1.2
    rw [hθr, div_le_iff₀ τ0, hSdef]
    nlinarith only [a]
  have θr1 : θr ≤ 1 := le_trans θrm (le_trans (min_le_left _ _) (min_le_left _ _))
  have θrQ : θr ≤ e / (32 * (Q + 1) ^ 2) :=
    le_trans θrm (le_trans (min_le_left _ _) (min_le_right _ _))
  have θrP : θr ≤ 1 / P := le_trans θrm (min_le_right _ _)
  have Sτ : 2 * S ≤ τ := by
    have := (div_le_iff₀ τ0).mp (show 2 * S / τ ≤ 1 from θr1)
    linarith
  have εwid : ε * wid ≤ zeta := (le_div_iff₀ wid0).mp g2.2
  -- sub-block counting
  set J : ℕ → ℕ := fun p => ⌊(p : ℝ) * τ / S⌋₊ with hJ
  have Jlo : ∀ p, (J p : ℝ) ≤ p * τ / S := fun p => Nat.floor_le (by positivity)
  have Jhi : ∀ p : ℕ, (p : ℝ) * τ / S < J p + 1 := fun p => Nat.lt_floor_add_one _
  have J0 : J 0 = 0 := by simp [hJ]
  have gap : ∀ p : ℕ, J p < J (p + 1) := by
    intro p
    have a := Jlo p
    have b := Jhi (p + 1)
    have two : 2 ≤ τ / S := (le_div_iff₀ S0).mpr Sτ
    have e' : ((p + 1 : ℕ) : ℝ) * τ / S = p * τ / S + τ / S := by push_cast; ring
    have : (J p : ℝ) < J (p + 1) := by linarith
    exact_mod_cast this
  have Jmono : Monotone J := monotone_nat_of_le_succ fun p => (gap p).le
  set n : ℕ → ℕ := fun p => J (p + 1) - J p with hn
  have n1 : ∀ p, 1 ≤ n p := fun p => Nat.sub_pos_of_lt (gap p)
  have ncast : ∀ p, (n p : ℝ) = J (p + 1) - J p := fun p => by
    simp only [hn]; rw [Nat.cast_sub (gap p).le]
  have nS : ∀ p, τ - S ≤ S * n p ∧ S * n p ≤ τ + S := by
    intro p
    have a := Jlo p
    have b := Jhi p
    have c := Jlo (p + 1)
    have d' := Jhi (p + 1)
    have e' : ((p + 1 : ℕ) : ℝ) * τ / S = p * τ / S + τ / S := by push_cast; ring
    have up : (n p : ℝ) ≤ τ / S + 1 := by rw [ncast]; linarith
    have lo : τ / S - 1 ≤ (n p : ℝ) := by rw [ncast]; linarith
    have m1' := mul_le_mul_of_nonneg_left up S0.le
    have m2' := mul_le_mul_of_nonneg_left lo S0.le
    have e1 : S * (τ / S + 1) = τ + S := by field_simp
    have e2 : S * (τ / S - 1) = τ - S := by field_simp
    exact ⟨by linarith, by linarith⟩
  set pb : ℕ → ℕ := fun j => Nat.findGreatest (fun p => J p ≤ j) (P - 1) with hpb
  have pbP : ∀ j, pb j < P := by
    intro j
    have : pb j ≤ P - 1 := Nat.findGreatest_le _
    omega
  have pblo : ∀ j, J (pb j) ≤ j := by
    intro j
    exact Nat.findGreatest_spec (P := fun p => J p ≤ j) (Nat.zero_le _) (by rw [J0]; omega)
  have pbhi : ∀ j < J P, j < J (pb j + 1) := by
    intro j hj
    by_contra c
    have c' : J (pb j + 1) ≤ j := not_lt.mp c
    have lt : pb j + 1 ≤ P - 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (pbP j)) with eq | lt
      · rw [Nat.succ_eq_add_one] at eq
        rw [eq] at c'; omega
      · omega
    have := Nat.le_findGreatest (P := fun p => J p ≤ j) lt c'
    simp only [hpb] at this
    omega
  have pbeq : ∀ j p, p < P → J p ≤ j → j < J (p + 1) → pb j = p := by
    intro j p hp lo hi'
    have ge : p ≤ pb j := Nat.le_findGreatest (P := fun p => J p ≤ j) (by omega) lo
    refine le_antisymm ?_ ge
    by_contra c
    have : J (p + 1) ≤ J (pb j) := Jmono (by omega)
    have := pblo j
    omega
  set Δ : ℕ → ℝ := fun p => f (p + 1) - f p with hΔ
  set G : ℕ → ℝ := fun j =>
    f (pb j) + ((j : ℝ) - J (pb j)) / n (pb j) * Δ (pb j) with hG
  have G0 : G 0 = 0 := by
    have : pb 0 = 0 := pbeq 0 0 (by omega) (by rw [J0]) (by
      have := gap 0; omega)
    simp [hG, this, J0, f0]
  set Js : ℕ := J P - 1 with hJs
  have JP1 : 1 ≤ J P := by
    have := Jmono P1
    have g := gap 0
    rw [J0] at g
    simp only [Nat.zero_add] at g
    omega
  have JsP : Js < J P := by omega
  have Gstep : ∀ j, j + 1 < J P → G (j + 1) - G j = Δ (pb j) / n (pb j) := by
    intro j hj
    set p := pb j with hp
    have lo := pblo j
    have hi' := pbhi j (by omega)
    rw [← hp] at lo hi'
    have np : (n p : ℝ) ≠ 0 := by
      have := n1 p
      positivity
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi') with lt | eq
    · have same : pb (j + 1) = p := pbeq (j + 1) p (pbP j) (by omega) (by omega)
      simp only [hG, same, ← hp]
      push_cast; ring
    · rw [Nat.succ_eq_add_one] at eq
      have pP : p + 1 < P := by
        by_contra c
        have : p + 1 = P := by have := pbP j; omega
        rw [this] at eq; omega
      have next : pb (j + 1) = p + 1 :=
        pbeq (j + 1) (p + 1) pP (by omega) (by rw [eq]; exact gap (p + 1))
      have last : (j : ℝ) - J p = n p - 1 := by
        have c : ((j + 1 : ℕ) : ℝ) = J (p + 1) := by exact_mod_cast eq
        push_cast at c
        rw [ncast]; linarith
      have start : (((j + 1 : ℕ)) : ℝ) - J (p + 1) = 0 := by
        rw [eq]; ring
      simp only [hG, next, ← hp, start, last, zero_div, zero_mul, add_zero]
      have : f (p + 1) = f p + Δ p := by simp only [hΔ]; ring
      rw [this]; field_simp; ring
  have incr : ∀ p < P, |Δ p / n p| / ε ≤ m * d * (|(Δ p) / τ| * (1 + θr)) := by
    intro p _
    have np : (0 : ℝ) < n p := by
      have := n1 p; positivity
    have lo := (nS p).1
    have τS : 0 < τ - S := by linarith
    have key : τ ≤ S * n p * (1 + θr) := by
      have a := mul_le_mul_of_nonneg_right lo (show 0 ≤ 1 + θr by linarith)
      have b : τ ≤ (τ - S) * (1 + θr) := by
        have e' : (τ - S) * (1 + θr) = τ + S - S * θr := by
          rw [hθr]; field_simp; ring
        have : S * θr ≤ S := mul_le_of_le_one_right S0.le θr1
        linarith
      linarith
    have lhs : |Δ p / n p| / ε = |Δ p / τ| * (τ / (ε * n p)) := by
      rw [abs_div, abs_div, abs_of_pos np, abs_of_pos τ0]
      field_simp
    have ratio : τ / (ε * n p) ≤ m * d * (1 + θr) := by
      rw [div_le_iff₀ (mul_pos ε0 np)]
      have e' : m * d * (1 + θr) * (ε * n p) = S * n p * (1 + θr) := by
        rw [hSdef]; ring
      linarith
    rw [lhs]
    refine le_trans (mul_le_mul_of_nonneg_left ratio (abs_nonneg _)) (le_of_eq ?_)
    ring
  have qQ' : ∀ p < P, |Δ p / τ| ≤ Q := fun p hp => qQ p hp
  have incrQ : ∀ p < P, |Δ p / n p| / ε ≤ m * (2 * d * Q) := by
    intro p hp
    refine le_trans (incr p hp) ?_
    have a : |Δ p / τ| * (1 + θr) ≤ Q * 2 :=
      mul_le_mul (qQ' p hp) (by linarith) (by linarith) Q0
    have := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ m * d by positivity)
    nlinarith only [this]
  -- steering
  have steer : ∀ D : ℝ, ∃ z : ℤ, |D| ≤ Dmax →
      |h * z - D| ≤ m * h ∧ glow d h m |D| / (2 * (2 * m + 1)) ≤ tconv d h w m z := by
    intro D
    by_cases hD : |D| ≤ Dmax
    · obtain ⟨z, hz⟩ := reach_site h0 d0 m1 hD wsmall
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun c => absurd c hD⟩
  choose zf hzf using steer
  set iseq : ℕ → ℤ := fun j => Nat.rec (motive := fun _ => ℤ) 0
    (fun j i => i + zf (G (j + 1) / ε - h * i)) j with hiseq
  have iseq0 : iseq 0 = 0 := rfl
  have iseqS : ∀ j, iseq (j + 1) = iseq j + zf (G (j + 1) / ε - h * iseq j) := fun _ => rfl
  set β : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ) (κ - μ)
    (fun j b => min (κ - μ) (b + S * Γ (pb j))) j with hβ
  have β0 : β 0 = κ - μ := rfl
  have βS : ∀ j, β (j + 1) = min (κ - μ) (β j + S * Γ (pb j)) := fun _ => rfl
  have βcap : ∀ j, β j ≤ κ - μ := by
    intro j
    cases j with
    | zero => rw [β0]
    | succ j => rw [βS]; exact min_le_left _ _
  have Dbound : ∀ j, j + 1 < J P → |h * iseq j - G j / ε| ≤ m * h →
      |G (j + 1) / ε - h * iseq j|
        ≤ m * d * (|Δ (pb j) / τ| * (1 + θr)) + m * h := by
    intro j hj near
    have e' : G (j + 1) / ε - h * iseq j
        = (G (j + 1) - G j) / ε - (h * iseq j - G j / ε) := by ring
    rw [e']
    refine le_trans (abs_sub _ _) (add_le_add ?_ near)
    rw [abs_div, abs_of_pos ε0, Gstep j hj]
    exact incr _ (pbP j)
  have Dsmall : ∀ j, j + 1 < J P → |h * iseq j - G j / ε| ≤ m * h →
      |G (j + 1) / ε - h * iseq j| ≤ Dmax := by
    intro j hj near
    refine le_trans (Dbound j hj near) ?_
    have a : |Δ (pb j) / τ| * (1 + θr) ≤ Q * 2 :=
      mul_le_mul (qQ' _ (pbP j)) (by linarith) (by linarith) Q0
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ m * d by positivity)
    have c : (0 : ℝ) ≤ m * d := by positivity
    rw [hDmax]; nlinarith only [b, c]
  have track : ∀ j ≤ Js, |h * iseq j - G j / ε| ≤ m * h := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [iseq0, G0]
        simp only [Int.cast_zero, mul_zero, zero_div, sub_zero, abs_zero]
        positivity
    | succ j ih =>
        intro hj
        have jP : j + 1 < J P := by omega
        have prev := ih (by omega)
        have z := (hzf _ (Dsmall j jP prev)).1
        rw [iseqS]
        have e' : h * ((iseq j + zf (G (j + 1) / ε - h * iseq j) : ℤ) : ℝ) - G (j + 1) / ε
            = h * (zf (G (j + 1) / ε - h * iseq j) : ℝ)
              - (G (j + 1) / ε - h * iseq j) := by push_cast; ring
        rw [e']; exact z
  have grow : ∀ j < Js, Real.exp (β (j + 1) / ε)
      ≤ Real.exp (β j / ε) * Λ (pb j) ^ m * tconv d h w m (iseq (j + 1) - iseq j) := by
    intro j hj
    have jP : j + 1 < J P := by omega
    have near := track j hj.le
    set D := G (j + 1) / ε - h * iseq j with hD
    have zz := hzf D (Dsmall j jP near)
    have diff : iseq (j + 1) - iseq j = zf D := by rw [iseqS, ← hD]; ring
    rw [diff]
    set p := pb j with hp
    have pP : p < P := pbP j
    set q := |Δ p / τ| with hq
    have q0 : 0 ≤ q := abs_nonneg _
    have qle : q ≤ Q := qQ' p pP
    have gpos := glow_pos h0 d0 m1 |D|
    have tpos : 0 < tconv d h w m (zf D) :=
      lt_of_lt_of_le (div_pos gpos (by positivity)) zz.2
    have sq : 0 < Real.sqrt (2 * Real.pi * (m * d)) := Real.sqrt_pos.mpr (by positivity)
    have lg : -(m * d * e / 16) - (|D| + m * h / 2) ^ 2 / (2 * (m * d))
        ≤ Real.log (tconv d h w m (zf D)) := by
      refine le_trans ?_ (Real.log_le_log (div_pos gpos (by positivity)) zz.2)
      have e' : glow d h m |D| / (2 * (2 * m + 1))
          = (m * h / Real.sqrt (2 * Real.pi * (m * d)) / (2 * (2 * m + 1)))
            * Real.exp (-(|D| + m * h / 2) ^ 2 / (2 * (m * d))) := by
        unfold glow; ring
      have pos : 0 < m * h / Real.sqrt (2 * Real.pi * (m * d)) / (2 * (2 * m + 1)) := by
        positivity
      rw [e', Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
      linarith
    have quad : (|D| + m * h / 2) ^ 2 / (2 * (m * d))
        ≤ m * d * (q ^ 2 / 2 + e / 8) := by
      have a : |D| + m * h / 2 ≤ m * d * (q * (1 + θr) + s) := by
        have b := Dbound j jP near
        rw [← hD, ← hp, ← hq] at b
        have e' : m * d * (q * (1 + θr) + s)
            = m * d * (q * (1 + θr)) + (m * h + m * h / 2) := by
          rw [hs]; field_simp; ring
        linarith
      have a0 : 0 ≤ |D| + m * h / 2 := by positivity
      have b := div_le_div_of_nonneg_right (pow_le_pow_left₀ a0 a 2)
        (show (0 : ℝ) ≤ 2 * (m * d) by positivity)
      have c : (m * d * (q * (1 + θr) + s)) ^ 2 / (2 * (m * d))
          = m * d * ((q * (1 + θr) + s) ^ 2 / 2) := by field_simp
      have main : (q * (1 + θr) + s) ^ 2 / 2 ≤ q ^ 2 / 2 + e / 8 := by
        have split : (q * (1 + θr) + s) ^ 2 / 2
            = q ^ 2 / 2 + (q * s + s ^ 2 / 2) + ((q + s) * q * θr + q ^ 2 * θr ^ 2 / 2) := by
          ring
        have first : q * s + s ^ 2 / 2 ≤ e / 16 := by
          have s2 : s ^ 2 ≤ s := by nlinarith only [s0, s1]
          have qs : q * s ≤ Q * s := mul_le_mul_of_nonneg_right qle s0
          nlinarith only [s2, qs, sQ, s0]
        have second : (q + s) * q * θr + q ^ 2 * θr ^ 2 / 2 ≤ e / 16 := by
          have θ2 : θr ^ 2 ≤ θr := by nlinarith only [θr0, θr1]
          have a1 : (q + s) * q ≤ (Q + 1) * (Q + 1) :=
            mul_le_mul (by linarith) (by linarith) q0 (by linarith)
          have a2 : q ^ 2 ≤ (Q + 1) ^ 2 := pow_le_pow_left₀ q0 (by linarith) 2
          have b1 := mul_le_mul_of_nonneg_right a1 θr0.le
          have b2 := mul_le_mul a2 θ2 (sq_nonneg _) (sq_nonneg _)
          have b3 := (le_div_iff₀ (show (0 : ℝ) < 32 * (Q + 1) ^ 2 by positivity)).mp θrQ
          nlinarith only [b1, b2, b3, θr0, e0]
        linarith
      rw [c] at b
      exact le_trans b (mul_le_mul_of_nonneg_left main (by positivity))
    have total : S * Γ p / ε
        ≤ m * Real.log (Λ p) + Real.log (tconv d h w m (zf D)) := by
      have a := mul_le_mul_of_nonneg_left (logΛ p pP) mr.le
      have e' : S * Γ p / ε = m * d * (rlow p - e - q ^ 2 / 2) := by
        have : q ^ 2 = ((f (p + 1) - f p) / τ) ^ 2 := by rw [hq, sq_abs]
        rw [this, hSdef]; simp only [hΓ]; field_simp
      have slack : 0 ≤ m * d * e / 16 := by positivity
      rw [e']
      nlinarith only [a, lg, quad, slack]
    have step : β (j + 1) / ε ≤ β j / ε + S * Γ p / ε := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ ε0.le
      rw [βS, ← hp]; exact min_le_right _ _
    have Λp := Λpos p pP
    have rhs : Real.exp (β j / ε) * Λ p ^ m * tconv d h w m (zf D)
        = Real.exp (β j / ε + (m * Real.log (Λ p) + Real.log (tconv d h w m (zf D)))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log Λp, Real.exp_log tpos,
        mul_assoc]
    rw [rhs, Real.exp_le_exp]
    linarith
  -- the budget stays positive
  set wv : ℕ → ℝ := fun i => S * Γ (pb i) with hwv
  set vv : ℕ → ℝ := fun i => τ * Γ (pb i) / n (pb i) with hvv
  have βform : ∀ j, ∃ a ≤ j, β j = κ - μ + ∑ i ∈ Finset.Ico a j, wv i := by
    intro j
    induction j with
    | zero => exact ⟨0, le_rfl, by simp [β0]⟩
    | succ j ih =>
        obtain ⟨a, ha, he⟩ := ih
        rcases le_total (κ - μ) (β j + S * Γ (pb j)) with c | c
        · exact ⟨j + 1, le_rfl, by rw [βS, min_eq_left c]; simp⟩
        · refine ⟨a, by omega, ?_⟩
          rw [βS, min_eq_right c, Finset.sum_Ico_succ_top ha, he]
          simp only [hwv]; ring
  have blockpb : ∀ p < P, ∀ i, J p ≤ i → i < J (p + 1) → vv i = τ * Γ p / n p := by
    intro p hp i lo hi'
    simp only [hvv, pbeq i p hp lo hi']
  have partsum : ∀ p < P, ∀ a, J p ≤ a → a ≤ J (p + 1) →
      (∑ i ∈ Finset.Ico (J p) a, vv i) = ((a - J p : ℕ) : ℝ) * (τ * Γ p / n p) := by
    intro p hp a _ hi'
    rw [Finset.sum_congr rfl (fun i hi => blockpb p hp i (Finset.mem_Ico.mp hi).1
      (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hi')), Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
  have fullsum : ∀ p < P, (∑ i ∈ Finset.Ico (J p) (J (p + 1)), vv i) = τ * Γ p := by
    intro p hp
    rw [partsum p hp _ (gap p).le le_rfl]
    have : (n p : ℝ) ≠ 0 := by
      have := n1 p; positivity
    show (n p : ℝ) * (τ * Γ p / n p) = τ * Γ p
    field_simp
  have partbound : ∀ p < P, ∀ a, J p ≤ a → a ≤ J (p + 1) →
      |∑ i ∈ Finset.Ico (J p) a, vv i| ≤ μ / 4 := by
    intro p hp a lo hi'
    rw [partsum p hp a lo hi']
    have np : (0 : ℝ) < n p := by
      have := n1 p; positivity
    have frac : |((a - J p : ℕ) : ℝ) * (τ * Γ p / n p)|
        = (((a - J p : ℕ) : ℝ) / n p) * |τ * Γ p| := by
      rw [abs_mul, Nat.abs_cast, abs_div, abs_of_pos np]; ring
    have le1 : ((a - J p : ℕ) : ℝ) / n p ≤ 1 := by
      rw [div_le_one np]
      have : a - J p ≤ n p := by simp only [hn]; omega
      exact_mod_cast this
    rw [frac]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) le1) (blockfacts p hp).2
  have across : ∀ a b : ℕ, a ≤ b → b ≤ P →
      -(F (t - a * τ) - F (t - b * τ)) - 2 * ((b : ℝ) - a) * τ * e
        ≤ ∑ i ∈ Finset.Ico (J a) (J b), vv i := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b hab ih =>
        intro hb
        have prev := ih (by omega)
        have one := (blockfacts b (by omega)).1
        rw [← Finset.sum_Ico_consecutive vv (Jmono hab) (gap b).le, fullsum b (by omega)]
        push_cast at one ⊢
        linarith
  have allsum : ∀ a b : ℕ, a ≤ b → b ≤ J P →
      (∑ i ∈ Finset.Ico a b, |vv i|) ≤ P * (μ / 4) := by
    intro a b _ hb
    have full : ∀ q ≤ P, (∑ i ∈ Finset.Ico (J 0) (J q), |vv i|) ≤ q * (μ / 4) := by
      intro q
      induction q with
      | zero => intro _; simp
      | succ q ih =>
          intro hq
          have prev := ih (by omega)
          rw [← Finset.sum_Ico_consecutive (fun i => |vv i|) (Jmono (Nat.zero_le q))
            (gap q).le]
          have one : (∑ i ∈ Finset.Ico (J q) (J (q + 1)), |vv i|) ≤ μ / 4 := by
            have qP : q < P := by omega
            have np : (0 : ℝ) < n q := by
              have := n1 q; positivity
            rw [Finset.sum_congr rfl (fun i hi => by
              rw [blockpb q qP i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]),
              Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have e' : ((J (q + 1) - J q : ℕ) : ℝ) * |τ * Γ q / n q| = |τ * Γ q| := by
              show (n q : ℝ) * |τ * Γ q / n q| = |τ * Γ q|
              rw [abs_div, abs_of_pos np]; field_simp
            rw [e']; exact (blockfacts q qP).2
          push_cast
          linarith
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _)
      (full P le_rfl)
    rw [J0]
    exact Finset.Ico_subset_Ico (Nat.zero_le _) hb
  have approx : ∀ a b : ℕ, a ≤ b → b ≤ J P →
      (∑ i ∈ Finset.Ico a b, vv i) - μ / 2 ≤ ∑ i ∈ Finset.Ico a b, wv i := by
    intro a b hab hb
    have each : ∀ i ∈ Finset.Ico a b, vv i - θr * |vv i| ≤ wv i := by
      intro i _
      set p := pb i with hp
      have np : (0 : ℝ) < n p := by
        have := n1 p; positivity
      have close : |S * n p - τ| ≤ θr * τ := by
        have a1 := (nS p).1
        have a2 := (nS p).2
        have e' : θr * τ = 2 * S := by rw [hθr]; field_simp
        rw [abs_le]; constructor <;> linarith [S0]
      have diff : |wv i - vv i| ≤ θr * |vv i| := by
        have e' : wv i - vv i = Γ p / n p * (S * n p - τ) := by
          simp only [hwv, hvv, ← hp]; field_simp
        have e2 : |vv i| = |Γ p / n p| * τ := by
          have : vv i = Γ p / n p * τ := by simp only [hvv, ← hp]; ring
          rw [this, abs_mul, abs_of_pos τ0]
        rw [e', abs_mul, e2]
        have := mul_le_mul_of_nonneg_left close (abs_nonneg (Γ p / n p))
        nlinarith only [this]
      linarith [(abs_le.mp diff).1]
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at sum
    have small : θr * (∑ i ∈ Finset.Ico a b, |vv i|) ≤ μ / 2 := by
      have a1 := mul_le_mul θrP (allsum a b hab hb)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have e' : 1 / (P : ℝ) * (P * (μ / 4)) = μ / 4 := by field_simp
      linarith
    linarith
  have pbmono : ∀ a j : ℕ, a ≤ j → pb a ≤ pb j := by
    intro a j haj
    exact Nat.le_findGreatest (P := fun p => J p ≤ j) (Nat.findGreatest_le _)
      (le_trans (pblo a) haj)
  have βlow : ∀ j ≤ Js, 2 * μ ≤ β j := by
    intro j hj
    obtain ⟨a, haj, he⟩ := βform j
    have jP : j < J P := by omega
    have aP : a < J P := by omega
    have le := pbmono a j haj
    have e1 : (∑ i ∈ Finset.Ico a j, vv i)
        = (∑ i ∈ Finset.Ico (J (pb a)) (J (pb j)), vv i)
          - (∑ i ∈ Finset.Ico (J (pb a)) a, vv i)
          + ∑ i ∈ Finset.Ico (J (pb j)) j, vv i := by
      have x1 := Finset.sum_Ico_consecutive vv (pblo a) haj
      have x2 := Finset.sum_Ico_consecutive vv (Jmono le) (pblo j)
      linarith
    have s1 := across (pb a) (pb j) le (pbP j).le
    have s2 := abs_le.mp (partbound (pb a) (pbP a) a (pblo a) (pbhi a aP).le)
    have s3 := abs_le.mp (partbound (pb j) (pbP j) j (pblo j) (pbhi j jP).le)
    have win : F (t - pb a * τ) - F (t - pb j * τ) ≤ Mw := by
      refine hMw _ _ (back _ (pbP j).le).1 ?_ (back _ (pbP a).le).2
      have := mul_le_mul_of_nonneg_right
        (show (pb a : ℝ) ≤ pb j by exact_mod_cast le) τ0.le
      linarith
    have time : 2 * ((pb j : ℝ) - pb a) * τ * e ≤ μ / 2 := by
      have a1 : ((pb j : ℝ) - pb a) * τ ≤ t := by
        have := (blocktime (pb j) (pbP j).le).2
        have : (0 : ℝ) ≤ (pb a : ℝ) * τ := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 2 * e by linarith)
      nlinarith only [this, te]
    have s4 := approx a j haj jP.le
    rw [he]
    linarith [s2.1, s2.2, s3.1, s3.2]
  have pbJs : pb Js = P - 1 := by
    refine pbeq Js (P - 1) (by omega) ?_ ?_
    · have := gap (P - 1)
      have e' : P - 1 + 1 = P := by omega
      rw [e'] at this
      omega
    · have e' : P - 1 + 1 = P := by omega
      rw [e']; exact JsP
  have βend : κ - c2 - 3 * μ ≤ β Js := by
    obtain ⟨a, haj, he⟩ := βform Js
    have aP : a < J P := by omega
    have le : pb a ≤ P := (pbP a).le
    have e1 : (∑ i ∈ Finset.Ico a Js, vv i)
        = (∑ i ∈ Finset.Ico (J (pb a)) (J P), vv i)
          - (∑ i ∈ Finset.Ico (J (pb a)) a, vv i) - vv Js := by
      have x1 := Finset.sum_Ico_consecutive vv (pblo a) haj
      have x2 := Finset.sum_Ico_consecutive vv (le_trans (pblo a) haj) JsP.le
      have x3 : (∑ i ∈ Finset.Ico Js (J P), vv i) = vv Js := by
        have : J P = Js + 1 := by omega
        rw [this, Finset.sum_Ico_succ_top le_rfl]; simp
      linarith
    have s1 := across (pb a) P le le_rfl
    rw [Pτ, sub_self, F0, sub_zero] at s1
    have s2 := abs_le.mp (partbound (pb a) (pbP a) a (pblo a) (pbhi a aP).le)
    have s3 : vv Js ≤ μ / 4 := by
      have np : (1 : ℝ) ≤ n (pb Js) := by exact_mod_cast n1 _
      have b := (blockfacts (pb Js) (pbP Js)).2
      refine le_trans (le_abs_self _) ?_
      have : |vv Js| = |τ * Γ (pb Js)| / n (pb Js) := by
        simp only [hvv]
        rw [abs_div, Nat.abs_cast]
      rw [this]
      exact le_trans (div_le_self (abs_nonneg _) np) b
    have win : F (t - pb a * τ) ≤ c2 :=
      (costc _ (back _ le)).le
    have time : 2 * ((P : ℝ) - pb a) * τ * e ≤ μ / 2 := by
      have a1 : ((P : ℝ) - pb a) * τ ≤ t := by
        have : (0 : ℝ) ≤ (pb a : ℝ) * τ := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 2 * e by linarith)
      nlinarith only [this, te]
    have s4 := approx a Js haj JsP.le
    rw [he]
    linarith [s2.1, s2.2]
  -- generations
  set nt : ℕ := ⌊t / (ε * d)⌋₊ with hnt
  have JPm : J P * m ≤ nt := by
    apply Nat.le_floor
    have a := Jlo P
    rw [Pτ] at a
    have e' : t / S * m = t / (ε * d) := by rw [hSdef]; field_simp
    push_cast
    rw [← e']
    exact mul_le_mul_of_nonneg_right a mr.le
  have ntlt : nt < (J P + 1) * m := by
    have a := Jhi P
    rw [Pτ] at a
    have e' : t / S * m = t / (ε * d) := by rw [hSdef]; field_simp
    have b := mul_lt_mul_of_pos_right a mr
    rw [e'] at b
    have c : (nt : ℝ) ≤ t / (ε * d) := Nat.floor_le (div_nonneg ht.le εd.le)
    have : (nt : ℝ) < ((J P + 1) * m : ℕ) := by push_cast; linarith
    exact_mod_cast this
  set R2 : ℕ := nt - Js * m with hR2
  have Jsm : Js * m + m = J P * m := by
    have : J P = Js + 1 := by omega
    rw [this]; ring
  have R2lo : m ≤ R2 := by omega
  have R2hi : R2 < 2 * m := by
    have : (J P + 1) * m = Js * m + 2 * m := by
      have : J P = Js + 1 := by omega
      rw [this]; ring
    omega
  set jj : ℕ → ℕ := fun k => min (k / m) Js with hjj
  set ss : ℕ → ℕ := fun k => k - jj k * m with hss
  have decomp : ∀ k, jj k * m + ss k = k := by
    intro k
    have : jj k * m ≤ k :=
      le_trans (Nat.mul_le_mul_right m (min_le_left _ _)) (Nat.div_mul_le_self k m)
    simp only [hss]; omega
  have ssle : ∀ k ≤ nt, ss k ≤ R2 := by
    intro k hk
    by_cases c : k / m < Js
    · have : jj k = k / m := min_eq_left c.le
      have : ss k = k % m := by
        simp only [hss, this]
        have := Nat.div_add_mod k m
        rw [Nat.mul_comm] at this; omega
      have := Nat.mod_lt k (show 0 < m by omega)
      omega
    · have : jj k = Js := min_eq_right (not_lt.mp c)
      simp only [hss, this]; omega
  have sslt : ∀ k < nt, ss k < R2 := by
    intro k hk
    by_cases c : k / m < Js
    · have : jj k = k / m := min_eq_left c.le
      have : ss k = k % m := by
        simp only [hss, this]
        have := Nat.div_add_mod k m
        rw [Nat.mul_comm] at this; omega
      have := Nat.mod_lt k (show 0 < m by omega)
      omega
    · have e' : jj k = Js := min_eq_right (not_lt.mp c)
      have := decomp k
      rw [e'] at this
      omega
  have jjle : ∀ k, jj k ≤ Js := fun k => min_le_right _ _
  have jjnt : jj nt = Js := by
    refine min_eq_right ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have ssnt : ss nt = R2 := by simp only [hss, jjnt, hR2]
  -- profiles
  set Xv : ℕ → ℕ → ℤ → ℝ := fun j s i =>
    Real.exp (β j / ε) * Λ (pb j) ^ s * tconv d h w s (i - iseq j) with hXv
  set Av : ℕ → ℤ → ℕ := fun k i => ⌊Xv (jj k) (ss k) i⌋₊ with hAv
  set mLk : ℕ → ℝ := fun k => mL (pb (jj k)) with hmLk
  set bv : ℕ → ℤ → ℕ := fun k i => ⌈(1 - ξ) * (mLk k * Av k i)⌉₊ with hbv
  set Sk : ℕ → ℕ → Finset ℤ := fun j s =>
    Finset.Icc (iseq j - ((s * w : ℕ) : ℤ)) (iseq j + (s * w : ℕ)) with hSk
  have memSk : ∀ j s i, i ∈ Sk j s ↔ |i - iseq j| ≤ ((s * w : ℕ) : ℤ) := by
    intro j s i
    simp only [hSk, Finset.mem_Icc, abs_le]
    constructor <;> intro c <;> constructor <;> omega
  have Xnonneg : ∀ j s i, 0 ≤ Xv j s i := fun j s i =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Λpos _ (pbP j)).le _))
      (tconv_nonneg _ _ _ _ _)
  have Xzero : ∀ j s i, i ∉ Sk j s → Xv j s i = 0 := by
    intro j s i hi'
    have : tconv d h w s (i - iseq j) = 0 := by
      by_contra c
      exact hi' ((memSk j s i).mpr (tconv_support d h w s _ c))
    simp only [hXv, this, mul_zero]
  have big2 : 2 / cmin ≤ Real.exp (μ / ε) := le_trans (le_max_left _ _) g3
  have bigξ : 1 / (ξ * cmin) ≤ Real.exp (μ / ε) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) g3
  have bigK : mLmax * Λmax ^ (2 * m) * Cmax + 1 ≤ Real.exp (μ / ε) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) g3
  have large : ∀ j ≤ Js, ∀ s ≤ 2 * m, ∀ i ∈ Sk j s,
      cmin * Real.exp (β j / ε) ≤ Xv j s i ∧ 1 / ξ ≤ Xv j s i ∧
        Real.exp (μ / ε) ≤ (1 - ξ) * Xv j s i := by
    intro j hj s hs i hi'
    have c := hcmin s (i - iseq j) hs ((memSk j s i).mp hi')
    have pow1 : 1 ≤ Λ (pb j) ^ s := one_le_pow₀ (Λ1 _ (pbP j))
    have first : cmin * Real.exp (β j / ε) ≤ Xv j s i := by
      have a : Real.exp (β j / ε) * 1 ≤ Real.exp (β j / ε) * Λ (pb j) ^ s :=
        mul_le_mul_of_nonneg_left pow1 (Real.exp_pos _).le
      rw [mul_one] at a
      rw [mul_comm]
      exact mul_le_mul a c cmin0.le (mul_nonneg (Real.exp_pos _).le
        (le_trans zero_le_one pow1))
    have two : Real.exp (μ / ε) * Real.exp (μ / ε) ≤ Real.exp (β j / ε) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [βlow j hj]) ε0.le
    have E0 := Real.exp_pos (μ / ε)
    have cE : 2 ≤ cmin * Real.exp (μ / ε) := by
      have := (div_le_iff₀ cmin0).mp big2
      linarith
    have chain : cmin * Real.exp (μ / ε) * Real.exp (μ / ε) ≤ Xv j s i := by
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left two cmin0.le) first
    refine ⟨first, ?_, ?_⟩
    · have a : 1 / ξ ≤ cmin * Real.exp (μ / ε) := by
        have b := (div_le_iff₀ (mul_pos ξ0 cmin0)).mp bigξ
        rw [div_le_iff₀ ξ0]; nlinarith only [b]
      refine le_trans a (le_trans ?_ chain)
      refine le_mul_of_one_le_right (mul_nonneg cmin0.le E0.le) ?_
      exact Real.one_le_exp (div_nonneg μ0.le ε0.le)
    · have a : 2 * Real.exp (μ / ε) ≤ Xv j s i :=
        le_trans (mul_le_mul_of_nonneg_right cE E0.le) chain
      have b : Xv j s i / 2 ≤ (1 - ξ) * Xv j s i := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - ξ by linarith)
          (Xnonneg j s i)
        linarith
      linarith
  have floorlow : ∀ X : ℝ, 0 ≤ X → 1 / ξ ≤ X → (1 - ξ) * X ≤ (⌊X⌋₊ : ℝ) := by
    intro X _ hX
    have a := (Nat.lt_floor_add_one X).le
    have b := (div_le_iff₀ ξ0).mp hX
    nlinarith only [a, b]
  -- the good events
  set good : ℕ → Set Tape := fun k =>
    {ω | (∀ i ∈ Sk (jj k) (ss k), bv k i ≤ tbirths k L ω i (Av k i)) ∧
      ∀ j' ∈ Sk (jj k) (ss k + 1), ⌊Xv (jj k) (ss k + 1) j'⌋₊
        ≤ arrivals k ω (Sk (jj k) (ss k)) (bv k) j'} with hgood
  have bK : ∀ k < nt, ∀ i ∈ Sk (jj k) (ss k), bv k i ≤ K := by
    intro k hk i hi'
    set j := jj k with hj
    set s := ss k with hs'
    have s2 : s ≤ 2 * m := by
      have := sslt k hk
      omega
    have X0 := Xnonneg j s i
    have Xup : Xv j s i ≤ Real.exp ((κ - μ) / ε) * (Λmax ^ (2 * m) * Cmax) := by
      have a : Real.exp (β j / ε) ≤ Real.exp ((κ - μ) / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (βcap j) ε0.le)
      have b : Λ (pb j) ^ s ≤ Λmax ^ (2 * m) :=
        le_trans (pow_le_pow_left₀ (Λpos _ (pbP j)).le (Λle _ (pbP j)) s)
          (pow_le_pow_right₀ Λmax1 s2)
      have c := hCmax' s (i - iseq j) s2 ((memSk j s i).mp hi')
      simp only [hXv]
      rw [mul_assoc]
      exact mul_le_mul a (mul_le_mul b c (tconv_nonneg _ _ _ _ _)
          (pow_nonneg (le_trans zero_le_one Λmax1) _))
        (mul_nonneg (pow_nonneg (Λpos _ (pbP j)).le _) (tconv_nonneg _ _ _ _ _))
        (Real.exp_pos _).le
    have bup : (1 - ξ) * (mLk k * Av k i) ≤ mLmax * Xv j s i := by
      have a : (Av k i : ℝ) ≤ Xv j s i := Nat.floor_le X0
      have b : mLk k ≤ mLmax := mLle _ (pbP _)
      have b0 : 0 ≤ mLk k := le_trans zero_le_one (mL1 _ (pbP _))
      have c := mul_le_mul b a (Nat.cast_nonneg _) mLmax0
      refine le_trans (mul_le_of_le_one_left (mul_nonneg b0 (Nat.cast_nonneg _))
        (by linarith)) c
    apply Nat.ceil_le.mpr
    refine le_trans bup ?_
    rw [KE]
    have a := mul_le_mul_of_nonneg_left Xup mLmax0
    have one : 1 ≤ Real.exp ((κ - μ) / ε) :=
      Real.one_le_exp (div_nonneg (by linarith) ε0.le)
    have split : Real.exp (κ / ε) = Real.exp ((κ - μ) / ε) * Real.exp (μ / ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [split]
    refine le_trans a (le_trans (le_of_eq (show _ =
      Real.exp ((κ - μ) / ε) * (mLmax * Λmax ^ (2 * m) * Cmax) by ring)) ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have next : ∀ k < nt, ∀ j', Av (k + 1) j' ≤ ⌊Xv (jj k) (ss k + 1) j'⌋₊ := by
    intro k hk j'
    by_cases same : jj (k + 1) = jj k
    · have s1 : ss (k + 1) = ss k + 1 := by
        have a := decomp k
        have b := decomp (k + 1)
        rw [same] at b
        omega
      simp only [hAv, same, s1, le_refl]
    · have lt : k / m < Js := by
        by_contra c
        have a : jj k = Js := min_eq_right (not_lt.mp c)
        have b : jj (k + 1) = Js := min_eq_right
          (le_trans (not_lt.mp c) (Nat.div_le_div_right (Nat.le_succ k)))
        exact same (by rw [a, b])
      have a : jj k = k / m := min_eq_left lt.le
      have div1 : (k + 1) / m = k / m + 1 := by
        have m0 : 0 < m := by omega
        rw [Nat.succ_div]
        split
        · rfl
        · rename_i nd
          refine absurd ?_ same
          simp only [hjj, Nat.succ_div, if_neg nd, add_zero]
      have b : jj (k + 1) = jj k + 1 := by
        simp only [hjj, div1]
        rw [min_eq_left (by omega), min_eq_left lt.le]
      have s0' : ss (k + 1) = 0 := by
        have dvd : m ∣ k + 1 := by
          by_contra nd
          rw [Nat.succ_div, if_neg nd] at div1
          omega
        simp only [hss, b, a, ← div1]
        rw [Nat.div_mul_cancel dvd, Nat.sub_self]
      have sm : ss k + 1 = m := by
        have x1 := decomp k
        have x2 := decomp (k + 1)
        rw [b, s0'] at x2
        have : (jj k + 1) * m = jj k * m + m := by ring
        omega
      have jlt : jj k < Js := by rw [a]; exact lt
      simp only [hAv, b, s0', sm]
      apply Nat.floor_le_floor
      by_cases at' : j' = iseq (jj k + 1)
      · have l : Xv (jj k + 1) 0 j' = Real.exp (β (jj k + 1) / ε) := by
          simp only [hXv, at', pow_zero, mul_one, sub_self, tconv, if_pos]
        rw [l, at']
        exact grow (jj k) jlt
      · have l : Xv (jj k + 1) 0 j' = 0 := by
          have : j' - iseq (jj k + 1) ≠ 0 := sub_ne_zero.mpr at'
          simp only [hXv, tconv, if_neg this, mul_zero]
        rw [l]; exact Xnonneg _ _ _
  have induct : ∀ ω : Tape, (∀ k < nt, ω ∈ good k) → ∀ k ≤ nt, ∀ i,
      Av k i ≤ (population K ω k).count i := by
    intro ω hω k
    induction k with
    | zero =>
        intro _ i
        have j00 : jj 0 = 0 := by simp [hjj]
        have s00 : ss 0 = 0 := by simp [hss]
        simp only [hAv, j00, s00, population, List.count_replicate]
        by_cases c : i = 0
        · subst c
          simp only [beq_self_eq_true, if_true]
          apply Nat.floor_le_of_le
          have : Xv 0 0 0 = Real.exp ((κ - μ) / ε) := by
            simp [hXv, iseq0, tconv, β0]
          rw [this, KE]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ε0.le)
        · have : Xv 0 0 i = 0 := by
            simp [hXv, iseq0, tconv, c]
          simp [this]
    | succ k ih =>
        intro hk i
        have klt : k < nt := Nat.lt_of_succ_le hk
        have prev := ih klt.le
        have g := hω k klt
        refine le_trans (next k klt i) ?_
        by_cases mem : i ∈ Sk (jj k) (ss k + 1)
        · refine le_trans (g.2 i mem) ?_
          show _ ≤ (update K k ω (population K ω k)).count i
          exact arrivals_le_update (fun l _ => prev l) g.1 (bK k klt) i
        · rw [Xzero _ _ _ mem, Nat.floor_zero]
          exact Nat.zero_le _
  -- failure probability of one generation
  set q1 : ℝ := N0 * (L + 1) / ξ ^ 2 * Real.exp (-(μ / ε)) with hq1
  have onegen : ∀ k < nt, Pm (good k)ᶜ ≤ ENNReal.ofReal q1 := by
    intro k hk
    set j := jj k with hj
    set s := ss k with hs'
    have jle : j ≤ Js := jjle k
    have s2 : s + 1 ≤ 2 * m := by
      have := sslt k hk
      omega
    have jP : j < J P := by omega
    set p := pb j with hp
    have pP : p < P := pbP j
    set E1 := Real.exp (-(μ / ε)) with hE1
    -- time and place
    have rate : ∀ i ∈ Sk j s, rlow p ≤ ρp (ε * (k : ℝ) * d) (ε * (i : ℝ) * h) := by
      intro i hi'
      have lo := pblo j
      have hi'' := pbhi j jP
      rw [← hp] at lo hi''
      have kdec := decomp k
      rw [← hj, ← hs'] at kdec
      have kr : (k : ℝ) = (j : ℝ) * m + s := by exact_mod_cast kdec.symm
      set tm := ε * (k : ℝ) * d with htm
      have tm_eq : tm = S * j + ε * d * s := by rw [htm, hSdef, kr]; ring
      have tlo : p * τ - S ≤ tm := by
        have a := Jhi p
        rw [div_lt_iff₀ S0] at a
        have b : (J p : ℝ) ≤ j := by exact_mod_cast lo
        have c := mul_le_mul_of_nonneg_left b S0.le
        have d' : 0 ≤ ε * d * s := mul_nonneg εd.le (Nat.cast_nonneg _)
        nlinarith only [a, c, d', tm_eq]
      have thi : tm ≤ (p + 1) * τ + S := by
        have a := Jlo (p + 1)
        rw [le_div_iff₀ S0] at a
        push_cast at a
        have b : (j : ℝ) + 1 ≤ J (p + 1) := by exact_mod_cast hi''
        have c := mul_le_mul_of_nonneg_left b S0.le
        have d' : ε * d * s ≤ S * 2 := by
          have : (s : ℝ) ≤ 2 * m := by
            have : s ≤ 2 * m := by omega
            exact_mod_cast this
          have := mul_le_mul_of_nonneg_left this εd.le
          rw [hSdef]; nlinarith only [this]
        nlinarith only [a, c, d', tm_eq]
      have tmem : tm ∈ Icc (0 : ℝ) t := by
        refine ⟨by rw [htm]; positivity, ?_⟩
        have a : (nt : ℝ) ≤ t / (ε * d) := Nat.floor_le (div_nonneg ht.le εd.le)
        rw [le_div_iff₀ εd] at a
        have b : (k : ℝ) ≤ nt := by exact_mod_cast hk.le
        have c := mul_le_mul_of_nonneg_right b εd.le
        rw [htm]; nlinarith only [a, c]
      have tnear : |tm - p * τ| ≤ θ := by
        have : τ + S ≤ θ := by linarith
        rw [abs_le]; constructor <;> linarith
      -- position
      have jr := track j jle
      have off := (memSk j s i).mp hi'
      have n1r : (0 : ℝ) < n p := by
        have := n1 p; positivity
      have Gf : |G j - f p| ≤ zeta := by
        have e' : G j - f p = ((j : ℝ) - J p) / n p * Δ p := by
          simp only [hG, ← hp]; ring
        have fr0 : 0 ≤ ((j : ℝ) - J p) / n p := by
          have : (J p : ℝ) ≤ j := by exact_mod_cast lo
          exact div_nonneg (by linarith) n1r.le
        have fr1 : ((j : ℝ) - J p) / n p ≤ 1 := by
          rw [div_le_one n1r, ncast]
          have : (j : ℝ) ≤ J (p + 1) := by exact_mod_cast hi''.le
          linarith
        rw [e', abs_mul, abs_of_nonneg fr0]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) fr1) (Δsmall p pP)
      have near : |ε * (i : ℝ) * h - f p| ≤ 2 * zeta := by
        have offr : |h * ((i : ℝ) - iseq j)| ≤ 2 * m * w * h := by
          have a : |(i : ℝ) - iseq j| ≤ ((s * w : ℕ) : ℝ) := by exact_mod_cast off
          have b : ((s * w : ℕ) : ℝ) ≤ 2 * m * w := by
            have : s * w ≤ 2 * m * w := Nat.mul_le_mul_right w (by omega)
            exact_mod_cast this
          rw [abs_mul, abs_of_pos h0]
          have := mul_le_mul_of_nonneg_left (le_trans a b) h0.le
          nlinarith only [this]
        have total : |h * (i : ℝ) - G j / ε| ≤ wid := by
          have e' : h * (i : ℝ) - G j / ε
              = h * ((i : ℝ) - iseq j) + (h * iseq j - G j / ε) := by ring
          rw [e', hwid]
          exact le_trans (abs_add_le _ _) (add_le_add offr jr)
        have scaled : |ε * (i : ℝ) * h - G j| ≤ zeta := by
          have e' : ε * (i : ℝ) * h - G j = ε * (h * (i : ℝ) - G j / ε) := by
            field_simp
          rw [e', abs_mul, abs_of_pos ε0]
          exact le_trans (mul_le_mul_of_nonneg_left total ε0.le) εwid
        have a := abs_add_le (ε * (i : ℝ) * h - G j) (G j - f p)
        rw [sub_add_sub_cancel] at a
        linarith
      have fbox : |f p| ≤ Bx - 2 := zbox _ (back p pP.le)
      have zq : zeta ≤ 1 / 4 := min_le_right _ _
      have ibox : |ε * (i : ℝ) * h| ≤ Bx := by
        have a := abs_add_le (ε * (i : ℝ) * h - f p) (f p)
        rw [sub_add_cancel] at a
        linarith
      have time := hθ tm tmem (p * τ) (blocktime p pP.le) _ ibox tnear
      have space := hθx _ (blocktime p pP.le) (ε * (i : ℝ) * h) (f p) ibox
        (by linarith) (le_trans near zetaθ)
      have a1 := (abs_le.mp time).1
      have a2 := (abs_le.mp space).1
      refine le_trans ?_ (hρp tm tmem.1 _)
      simp only [hrlow]
      linarith
    have Alarge : ∀ i ∈ Sk j s, Real.exp (μ / ε) ≤ (Av k i : ℝ) := by
      intro i hi'
      have l := large j jle s (by omega) i hi'
      refine le_trans l.2.2 ?_
      have := floorlow _ (Xnonneg j s i) l.2.1
      simpa only [hAv, ← hj, ← hs'] using this
    have births : ∀ i ∈ Sk j s,
        Pm {ω | ¬ bv k i ≤ tbirths k L ω i (Av k i)} ≤ ENNReal.ofReal (L / ξ ^ 2 * E1) := by
      intro i hi'
      have Al := Alarge i hi'
      have A1 : 1 ≤ Av k i := by
        have : (1 : ℝ) ≤ Av k i :=
          le_trans (Real.one_le_exp (div_nonneg μ0.le ε0.le)) Al
        exact_mod_cast this
      have sub : {ω : Tape | ¬ bv k i ≤ tbirths k L ω i (Av k i)}
          ⊆ {ω | (tbirths k L ω i (Av k i) : ℝ) < (1 - ξ) * (mLk k * Av k i)} := by
        intro ω hω
        have a : tbirths k L ω i (Av k i) < bv k i := not_le.mp hω
        exact Nat.lt_ceil.mp a
      have fail := births_fail ρp ν ε d h k L i (Av k i) A1 (m := mLk k)
        (mL1 _ (pbP _)) ξ0 (hL p pP _ (rate i hi'))
      refine le_trans (measure_mono sub) (le_trans fail (ENNReal.ofReal_le_ofReal ?_))
      have Apos : (0 : ℝ) < Av k i := lt_of_lt_of_le (Real.exp_pos _) Al
      have inv : 1 / (Av k i : ℝ) ≤ E1 := by
        rw [hE1, Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) Al
      have e' : (L : ℝ) / (ξ ^ 2 * Av k i) = L / ξ ^ 2 * (1 / Av k i) := by
        field_simp
      rw [e']
      exact mul_le_mul_of_nonneg_left inv (by positivity)
    have arrive : ∀ j' ∈ Sk j (s + 1),
        Pm {ω | ¬ ⌊Xv j (s + 1) j'⌋₊ ≤ arrivals k ω (Sk j s) (bv k) j'}
          ≤ ENNReal.ofReal (1 / ξ ^ 2 * E1) := by
      intro j' hj'
      set Ev := ∑ i ∈ Sk j s, (bv k i : ℝ) * (mass d h (j' - i)).toReal with hEv
      have mLp : mLk k = mL p := rfl
      have mL0 : 0 ≤ mL p := le_trans zero_le_one (mL1 p pP)
      have conv_step : (∑ i ∈ Sk j s, Xv j s i
            * (if |j' - i| ≤ (w : ℤ) then (mass d h (j' - i)).toReal else 0))
          = Real.exp (β j / ε) * Λ p ^ s * tconv d h w (s + 1) (j' - iseq j) := by
        have img : Sk j s = (Finset.Icc (-((s * w : ℕ) : ℤ)) (s * w : ℕ)).map
            (addLeftEmbedding (iseq j)) := by
          rw [Finset.map_add_left_Icc]
          simp only [hSk, sub_eq_add_neg]
        rw [img, Finset.sum_map]
        simp only [tconv, Finset.mul_sum, addLeftEmbedding_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have e1 : iseq j + l - iseq j = l := by ring
        have e2 : j' - (iseq j + l) = j' - iseq j - l := by ring
        simp only [hXv, ← hp, e1, e2]
        ring
      have lower : (1 - ξ) ^ 2 * mL p
            * (Real.exp (β j / ε) * Λ p ^ s * tconv d h w (s + 1) (j' - iseq j)) ≤ Ev := by
        rw [← conv_step, Finset.mul_sum, hEv]
        refine Finset.sum_le_sum fun i hi' => ?_
        have l := large j jle s (by omega) i hi'
        have Afl : (1 - ξ) * Xv j s i ≤ (Av k i : ℝ) := by
          have := floorlow _ (Xnonneg j s i) l.2.1
          simpa only [hAv, ← hj, ← hs'] using this
        have bge : (1 - ξ) * (mL p * Av k i) ≤ (bv k i : ℝ) := by
          rw [← mLp]; exact Nat.le_ceil _
        have chain : (1 - ξ) ^ 2 * mL p * Xv j s i ≤ (bv k i : ℝ) := by
          refine le_trans ?_ bge
          have := mul_le_mul_of_nonneg_left Afl
            (mul_nonneg (show 0 ≤ 1 - ξ by linarith) mL0)
          nlinarith only [this]
        have mT : (if |j' - i| ≤ (w : ℤ) then (mass d h (j' - i)).toReal else 0)
            ≤ (mass d h (j' - i)).toReal := by
          split
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
        have mT0 : 0 ≤ (if |j' - i| ≤ (w : ℤ) then (mass d h (j' - i)).toReal else 0) := by
          split
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
        have := mul_le_mul chain mT mT0 (Nat.cast_nonneg _)
        nlinarith only [this]
      have XE : Xv j (s + 1) j' ≤ (1 - ξ) * Ev := by
        have tn : 0 ≤ Real.exp (β j / ε) * Λ p ^ s * tconv d h w (s + 1) (j' - iseq j) :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Λpos p pP).le _))
            (tconv_nonneg _ _ _ _ _)
        have a := mul_le_mul_of_nonneg_left lower (show 0 ≤ 1 - ξ by linarith)
        have cube : 1 - 3 * ξ ≤ (1 - ξ) ^ 3 := by
          have : 0 ≤ ξ ^ 2 * (3 - ξ) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith only [this]
        have b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right cube mL0) tn
        have e' : Xv j (s + 1) j' = (1 - 3 * ξ) * mL p
            * (Real.exp (β j / ε) * Λ p ^ s * tconv d h w (s + 1) (j' - iseq j)) := by
          have : (1 - 3 * ξ) * mL p = Λ p := rfl
          rw [this]; simp only [hXv, ← hp, pow_succ]; ring
        rw [e']
        refine le_trans b (le_trans (le_of_eq ?_) a)
        ring
      have l := large j jle (s + 1) s2 j' hj'
      have Xpos : 0 < Xv j (s + 1) j' :=
        lt_of_lt_of_le (div_pos one_pos ξ0) l.2.1
      have Ebig : Real.exp (μ / ε) ≤ Ev := by
        have a : (1 - ξ) * Xv j (s + 1) j' ≤ Xv j (s + 1) j' :=
          mul_le_of_le_one_left Xpos.le (by linarith)
        have b : (1 - ξ) * Ev ≤ Ev := by
          have : 0 ≤ Ev := Finset.sum_nonneg fun _ _ =>
            mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
          exact mul_le_of_le_one_left this (by linarith)
        linarith [l.2.2]
      have Epos : 0 < Ev := lt_of_lt_of_le (Real.exp_pos _) Ebig
      have sub : {ω : Tape | ¬ ⌊Xv j (s + 1) j'⌋₊ ≤ arrivals k ω (Sk j s) (bv k) j'}
          ⊆ {ω | (arrivals k ω (Sk j s) (bv k) j' : ℝ) < (1 - ξ) * Ev} := by
        intro ω hω
        have a : arrivals k ω (Sk j s) (bv k) j' < ⌊Xv j (s + 1) j'⌋₊ := not_le.mp hω
        have b : (arrivals k ω (Sk j s) (bv k) j' : ℝ) < ⌊Xv j (s + 1) j'⌋₊ := by
          exact_mod_cast a
        exact lt_of_lt_of_le b (le_trans (Nat.floor_le Xpos.le) XE)
      have fail := arrivals_fail ρp ν ε d h k (Sk j s) (bv k) j' Epos ξ0 le_rfl
      refine le_trans (measure_mono sub) (le_trans fail (ENNReal.ofReal_le_ofReal ?_))
      have inv : 1 / Ev ≤ E1 := by
        rw [hE1, Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) Ebig
      have e' : 1 / (ξ ^ 2 * Ev) = 1 / ξ ^ 2 * (1 / Ev) := by
        field_simp
      rw [e']
      exact mul_le_mul_of_nonneg_left inv (by positivity)
    have cover : (good k)ᶜ ⊆ (⋃ i ∈ Sk j s, {ω | ¬ bv k i ≤ tbirths k L ω i (Av k i)})
        ∪ ⋃ j' ∈ Sk j (s + 1),
          {ω | ¬ ⌊Xv j (s + 1) j'⌋₊ ≤ arrivals k ω (Sk j s) (bv k) j'} := by
      intro ω hω
      by_contra c
      rw [mem_union, not_or] at c
      apply hω
      refine ⟨fun i hi' => ?_, fun j' hj' => ?_⟩
      · by_contra d'
        exact c.1 (mem_biUnion hi' d')
      · by_contra d'
        exact c.2 (mem_biUnion hj' d')
    have card : ∀ u ≤ 2 * m, (Sk j u).card ≤ N0 := by
      intro u hu
      simp only [hSk, Int.card_Icc]
      have : u * w ≤ 2 * m * w := Nat.mul_le_mul_right w hu
      have e' : 4 * m * w = 2 * (2 * m * w) := by ring
      rw [hN0, e']
      omega
    have sumb : ∀ (u : ℕ), u ≤ 2 * m → ∀ (c : ℝ), 0 ≤ c → ∀ B : ℤ → Set Tape,
        (∀ i ∈ Sk j u, Pm (B i) ≤ ENNReal.ofReal c) →
        Pm (⋃ i ∈ Sk j u, B i) ≤ ENNReal.ofReal (N0 * c) := by
      intro u hu c c0 B hB'
      refine le_trans (measure_biUnion_finset_le _ _) (le_trans (Finset.sum_le_sum hB') ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ c0)
      exact_mod_cast card u hu
    have E10 : 0 ≤ E1 := (Real.exp_pos _).le
    have b1 := sumb s (by omega) (L / ξ ^ 2 * E1) (mul_nonneg (by positivity) E10) _ births
    have b2 := sumb (s + 1) s2 (1 / ξ ^ 2 * E1) (mul_nonneg (by positivity) E10) _ arrive
    refine le_trans (measure_mono cover) (le_trans (measure_union_le _ _)
      (le_trans (add_le_add b1 b2) (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) E10))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) E10))]
    congr 1
    rw [hq1]; ring
  -- the target
  set it : ℤ := ⌊x / (ε * h)⌋ with hit
  have final_off : |it - iseq Js| ≤ ((R2 * w : ℕ) : ℤ) := by
    have tr := track Js le_rfl
    have pend : P - 1 < P := by omega
    have xG : x - G Js = Δ (P - 1) / n (P - 1) := by
      have np : (n (P - 1) : ℝ) ≠ 0 := by
        have := n1 (P - 1); positivity
      have e' : P - 1 + 1 = P := by omega
      have last : (Js : ℝ) - J (P - 1) = n (P - 1) - 1 := by
        rw [ncast, e']
        have : (Js : ℝ) = J P - 1 := by
          rw [hJs, Nat.cast_sub JP1]; simp
        rw [this]; ring
      have fx : x = f (P - 1) + Δ (P - 1) := by
        simp only [hΔ, e', fP]; ring
      simp only [hG, pbJs, last]
      rw [fx]; field_simp; ring
    have a : |h * (it : ℝ) - x / ε| ≤ h := by
      have lo := Int.floor_le (x / (ε * h))
      have hi' := Int.lt_floor_add_one (x / (ε * h))
      rw [← hit] at lo hi'
      have e' : x / (ε * h) = x / ε / h := by field_simp
      rw [e'] at lo hi'
      rw [le_div_iff₀ h0] at lo
      rw [div_lt_iff₀ h0] at hi'
      rw [abs_le]; constructor <;> nlinarith only [lo, hi', h0]
    have b : |x / ε - G Js / ε| ≤ m * (2 * d * Q) := by
      rw [div_sub_div_same, xG, abs_div, abs_of_pos ε0]
      exact incrQ _ pend
    have total : |h * (it : ℝ) - h * iseq Js| ≤ h + m * (2 * d * Q) + m * h := by
      have e' : h * (it : ℝ) - h * iseq Js = (h * it - x / ε) + (x / ε - G Js / ε)
          - (h * iseq Js - G Js / ε) := by ring
      rw [e']
      exact le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add a b)) tr)
    have room : h + m * (2 * d * Q) + m * h ≤ (R2 : ℝ) * w * h := by
      have m1r : (1 : ℝ) ≤ m := by exact_mod_cast m1
      have c : h + m * (2 * d * Q) + m * h ≤ m * (2 * d * (Q + 1) + 2 * h) := by
        have : h ≤ m * h := le_mul_of_one_le_left h0.le m1r
        have : 0 ≤ (m : ℝ) * (2 * d) := by positivity
        nlinarith only [‹h ≤ m * h›, this]
      have d' := mul_le_mul_of_nonneg_left wbig mr.le
      have e' : (m : ℝ) * (w * h) ≤ R2 * (w * h) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast R2lo)
          (mul_nonneg (Nat.cast_nonneg _) h0.le)
      nlinarith only [c, d', e']
    have real : |(it : ℝ) - iseq Js| ≤ (R2 : ℝ) * w := by
      have := le_trans total room
      rw [← mul_sub, abs_mul, abs_of_pos h0, mul_comm] at this
      exact le_of_mul_le_mul_right this h0
    exact_mod_cast real
  have arrived : ∀ ω : Tape, (∀ k < nt, ω ∈ good k) →
      logDensity κ d h t x K ω ≤ (c1 : EReal) := by
    intro ω hω
    have c := induct ω hω nt le_rfl it
    have mem : it ∈ Sk Js R2 := (memSk _ _ _).mpr final_off
    have l := large Js le_rfl R2 (by omega) it mem
    have Av_nt : Av nt it = ⌊Xv Js R2 it⌋₊ := by simp only [hAv, jjnt, ssnt]
    have Alow : Real.exp ((β Js - μ) / ε) ≤ (Av nt it : ℝ) := by
      rw [Av_nt]
      refine le_trans ?_ (floorlow _ (Xnonneg _ _ _) l.2.1)
      have half : Xv Js R2 it / 2 ≤ (1 - ξ) * Xv Js R2 it := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - ξ by linarith)
          (Xnonneg Js R2 it)
        linarith
      refine le_trans ?_ half
      have cE : 2 ≤ cmin * Real.exp (μ / ε) := by
        have := (div_le_iff₀ cmin0).mp big2
        linarith
      have split : Real.exp (β Js / ε) = Real.exp ((β Js - μ) / ε) * Real.exp (μ / ε) := by
        rw [← Real.exp_add]; congr 1; ring
      have a := mul_le_mul_of_nonneg_left cE (Real.exp_pos ((β Js - μ) / ε)).le
      have b := l.1
      rw [split] at b
      nlinarith only [a, b]
    have countlow : Real.exp ((β Js - μ) / ε) ≤ ((population K ω nt).count it : ℝ) :=
      le_trans Alow (by exact_mod_cast c)
    have cpos : (0 : ℝ) < (population K ω nt).count it :=
      lt_of_lt_of_le (Real.exp_pos _) countlow
    have ne : (population K ω nt).count it ≠ 0 := by
      intro z0'
      rw [z0'] at cpos; simp at cpos
    rw [logDensity_eq ne, EReal.coe_le_coe_iff]
    rw [← hε, ← hnt, ← hit]
    have lg := Real.log_le_log (Real.exp_pos _) countlow
    rw [Real.log_exp] at lg
    have lgK : Real.log K = κ / ε := by
      rw [KE, Real.log_exp]
    rw [Real.log_div cpos.ne' Kpos.ne', lgK]
    have a := mul_le_mul_of_nonneg_left lg ε0.le
    have e1 : ε * ((β Js - μ) / ε) = β Js - μ := by field_simp
    have e2 : -ε * (Real.log ((population K ω nt).count it : ℝ) - κ / ε)
        = κ - ε * Real.log ((population K ω nt).count it : ℝ) := by field_simp; ring
    rw [e2]
    linarith
  have cover : {ω | (c1 : EReal) < logDensity κ d h t x K ω}
      ⊆ ⋃ k ∈ Finset.range nt, (good k)ᶜ := by
    intro ω hω
    by_contra c
    refine absurd hω (not_lt.mpr (arrived ω fun k hk => ?_))
    by_contra d'
    exact c (mem_biUnion (Finset.mem_range.mpr hk) d')
  have sum : Pm {ω | (c1 : EReal) < logDensity κ d h t x K ω}
      ≤ ENNReal.ofReal (nt * q1) := by
    refine le_trans (measure_mono cover) (le_trans (measure_biUnion_finset_le _ _)
      (le_trans (Finset.sum_le_sum fun k hk => onegen k (Finset.mem_range.mp hk)) ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine lt_of_le_of_lt sum ((ENNReal.ofReal_lt_ofReal_iff hη).mpr ?_)
  have ntle : (nt : ℝ) ≤ t / (ε * d) := Nat.floor_le (div_nonneg ht.le εd.le)
  have q10 : 0 ≤ q1 := by rw [hq1]; positivity
  have a : (nt : ℝ) * q1 ≤ U / ε * Real.exp (-(μ / ε)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ntle q10) (le_of_eq ?_)
    rw [hq1, hU]; field_simp
  have b : U / ε * Real.exp (-(μ / ε)) ≤ 1 * Real.exp (-(μ / 2 / ε)) := by
    rw [add_zero] at g4
    refine le_trans (mul_le_mul_of_nonneg_right g4 (Real.exp_pos _).le) (le_of_eq ?_)
    rw [one_mul, ← Real.exp_add]; congr 1; ring
  exact lt_of_le_of_lt (le_trans a b) g5



end

end Lip2105

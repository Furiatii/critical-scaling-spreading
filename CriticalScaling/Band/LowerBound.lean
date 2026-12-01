import CriticalScaling.Interfaces.InterfaceCosts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Lower bounds from continuous rates along strictly viable paths. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

private theorem lower_bound_of_pathwise_lower_approx {r : Growth}
    (hr : Measurable (Function.uncurry r))
    (rb : ∀ s y, 1 ≤ r s y ∧ r s y ≤ 2)
    (approx : ∀ t : ℝ, 0 < t → ∀ f : Path, ∀ ε > (0 : ℝ),
      ∃ (q : Growth) (g : Path), Continuous (Function.uncurry q) ∧
        (∀ s y, 1 ≤ q s y ∧ q s y ≤ r s y) ∧
        g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
          cost q t g b - cost q t g a ≤ cost r t f b - cost r t f a + ε)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c₁ : ℝ)
    (hc : cutoffValue r κ t x < (c₁ : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop, tapeLaw r ν (κ / Real.log (K : ℝ)) d h
        {ω | (c₁ : EReal) < logDensity κ d h t x K ω} < ENNReal.ofReal η := by
  have absr (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |r s y| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [(rb s y).1])]
    exact (rb s y).2
  have hi := integrand_integrable hr absr ht.le
  have nonneg : (0 : EReal) ≤ cutoffValue r κ t x := by
    have stop : IsStoppingRule t (fun _ => 0) :=
      ⟨fun _ => ⟨le_rfl, ht.le⟩, fun _ _ _ _ _ _ => rfl⟩
    unfold cutoffValue
    refine le_trans ?_ (le_sSup (show _ ∈ Set.range _ from ⟨⟨fun _ => 0, stop⟩, rfl⟩))
    refine le_sInf ?_
    rintro v ⟨f, _, _, _, rfl⟩
    simp [action]
  obtain ⟨c, hrc, hc₁⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hc0 : 0 < c := EReal.coe_lt_coe_iff.mp (nonneg.trans_lt hrc)
  have cg : c < c₁ := EReal.coe_lt_coe_iff.mp hc₁
  obtain ⟨f, hf0, hft, viable, prefixBound⟩ := viable_path ht.le hκ hc0 hi hrc
  let T := (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)
  have nonempty : T.Nonempty :=
    ⟨(0, 0), ⟨⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, ht.le⟩⟩, show (0 : ℝ) ≤ 0 from le_rfl⟩⟩
  have cont := cost_continuous (hi f) ht.le
  have onT : ContinuousOn (fun p : ℝ × ℝ => cost r t f p.2 - cost r t f p.1) T :=
    (cont.comp continuousOn_snd fun _ hp => hp.1.2).sub
      (cont.comp continuousOn_fst fun _ hp => hp.1.1)
  obtain ⟨p, hp, hmax⟩ := hT.exists_isMaxOn nonempty onT
  let m := κ - (cost r t f p.2 - cost r t f p.1)
  have hm : 0 < m := sub_pos.mpr (viable _ _ hp.1.1.1 hp.2 hp.1.2.2)
  have margin (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      cost r t f b - cost r t f a ≤ κ - m := by
    have hx : (a, b) ∈ T := ⟨⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩, hab⟩
    simpa only [m, sub_sub_cancel] using isMaxOn_iff.mp hmax (a, b) hx
  let μ := min m (c₁ - c) / 4
  have hμ : 0 < μ := div_pos (lt_min hm (sub_pos.mpr cg)) (by norm_num)
  have hμm : 4 * μ ≤ m := by
    have := min_le_left m (c₁ - c)
    dsimp [μ]
    linarith
  have hμc : 4 * μ ≤ c₁ - c := by
    have := min_le_right m (c₁ - c)
    dsimp [μ]
    linarith
  obtain ⟨qm, g, hqm, bounds, hg0, hgt, comb⟩ :=
    approx t ht f (2 * μ) (by positivity)
  have plus : ∀ s y, 1 ≤ qm s y ∧ qm s y ≤ 2 := fun s y =>
    ⟨(bounds s y).1, (bounds s y).2.trans (rb s y).2⟩
  have viable' (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      cost qm t g b - cost qm t g a < κ := by
    linarith only [comb a b ha hab hb, margin a b ha hab hb, hμm, hμ]
  have cost₀ (p : Growth) (z : Path) : cost p t z 0 = 0 := by simp [cost]
  have prefix' (s : ℝ) (hs : s ∈ Icc 0 t) : cost qm t g s ≤ c + 2 * μ := by
    have cmp := comb 0 s le_rfl hs.1 hs.2
    rw [cost₀, cost₀, sub_zero, sub_zero] at cmp
    linarith only [cmp, prefixBound s hs]
  have val := value_le ht.le
    (integrand_integrable hqm.measurable (B := 2)
      (fun s _ y => by
        rw [abs_of_nonneg (by linarith only [(plus s y).1])]
        exact (plus s y).2) ht.le) g (hg0.trans hf0) (hgt.trans hft) viable' prefix'
  have vqm := val.trans_lt (EReal.coe_lt_coe_iff.mpr
    (show c + 2 * μ < c₁ by linarith only [hμc, hμ]))
  have contRate : ContinuousRate qm := ⟨hqm.continuousOn, 1, 2, one_pos,
    fun s _ y => plus s y⟩
  obtain ⟨δ, hδ, low⟩ :=
    lower_core qm hqm.measurable contRate κ hκ t ht x c₁ vqm η hη
  exact ⟨δ, hδ, fun d h hd hd' hh hh' ν hν =>
    low d h hd hd' hh hh' ν hν r
      (fun s _ y => (bounds s y).2)⟩

theorem lower_bound_of_time_truncations {r : Growth}
    (hr : Measurable (Function.uncurry r))
    (rb : ∀ s y, 1 ≤ r s y ∧ r s y ≤ 2)
    (approx : ∀ t δ : ℝ, 0 < t → 0 < δ →
      ∃ (q : Growth) (S : Set ℝ),
        Measurable (Function.uncurry q) ∧ GrowthPathSandwich q 1 2 ∧
        (∀ s y, 1 ≤ q s y ∧ q s y ≤ r s y) ∧
        MeasurableSet S ∧ S ⊆ Icc 0 t ∧ (volume S).toReal < δ ∧
        (∀ s ∈ Icc 0 t, s ∉ S → ∀ y, r s y = q s y))
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c₁ : ℝ)
    (hc : cutoffValue r κ t x < (c₁ : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop, tapeLaw r ν (κ / Real.log (K : ℝ)) d h
        {ω | (c₁ : EReal) < logDensity κ d h t x K ω} < ENNReal.ofReal η := by
  apply lower_bound_of_pathwise_lower_approx hr rb _ κ hκ t ht x c₁ hc η hη
  intro T hT f ε hε
  let μ := ε / 2
  have hμ : 0 < μ := half_pos hε
  have hεμ : 2 * μ = ε := by dsimp [μ]; ring
  obtain ⟨q, S, hq, sandwich, bounds, hS, St, small, agree⟩ :=
    approx T (μ / 2) hT (half_pos hμ)
  have rb' (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : 0 ≤ r s y ∧ r s y ≤ 2 :=
    ⟨by linarith only [(rb s y).1], (rb s y).2⟩
  have qb' (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : 0 ≤ q s y ∧ q s y ≤ 2 :=
    ⟨by linarith only [(bounds s y).1], (bounds s y).2.trans (rb s y).2⟩
  have trunc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      cost q T f b - cost q T f a ≤ cost r T f b - cost r T f a + μ := by
    have cmp := cost_le_of_bad_times (p := q) (q := r) (f := f) (g := f)
      (e := 0) (d := 0) hT.le (by norm_num) le_rfl hq hr qb' rb' hS St
      (by intros; simp)
      (fun s hs avoid => by
        rw [add_zero, agree (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ avoid])
      ha hab hb
    linarith only [cmp, small]
  have ef : 0 ≤ energy f T := by
    have := energy_mono f le_rfl hT.le
    simpa only [energy_zero] using this
  obtain ⟨qm, _, hqm, _, horder, _, transfer⟩ :=
    sandwich T (f.pos 0) (energy f T) μ hT ef hμ
  obtain ⟨g, hg0, hgt, _, hcost⟩ := transfer f rfl le_rfl
  have comb (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      cost qm T g b - cost qm T g a ≤ cost r T f b - cost r T f a + 2 * μ := by
    linarith only [hcost a b ha hab hb, trunc a b ha hab hb]
  refine ⟨qm, g, hqm, fun s y => ⟨(horder s y).1,
    (horder s y).2.1.trans (bounds s y).2⟩, hg0, hgt, ?_⟩
  simpa only [hεμ] using comb

/-- Growth rate two in the open centered band and one outside it. -/
noncomputable def fixedBandRate (f : ℝ → ℝ) (s y : ℝ) : ℝ :=
  if |y| < f s then 2 else 1

/-- The lower-probability bound needs only continuity of the band's half-width. -/
theorem fixed_band_lower_bound (f : ℝ → ℝ) (hf : Continuous f)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c₁ : ℝ)
    (hc : cutoffValue (fixedBandRate f) κ t x < (c₁ : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop, tapeLaw (fixedBandRate f) ν (κ / Real.log (K : ℝ)) d h
        {ω | (c₁ : EReal) < logDensity κ d h t x K ω} < ENNReal.ofReal η := by
  let r := fixedBandRate f
  have hr : Measurable (Function.uncurry r) :=
    Measurable.ite
      (measurableSet_lt (continuous_snd.abs.measurable : Measurable (fun p : ℝ × ℝ => |p.2|))
        (hf.comp continuous_fst).measurable) measurable_const measurable_const
  have rb (s y : ℝ) : 1 ≤ r s y ∧ r s y ≤ 2 := by
    change 1 ≤ fixedBandRate f s y ∧ fixedBandRate f s y ≤ 2
    by_cases h : |y| < f s <;> simp [fixedBandRate, h]
  apply lower_bound_of_pathwise_lower_approx hr rb _ κ hκ t ht x c₁ hc η hη
  intro T hT p ε hε
  let q (n : ℕ) : Growth := fun s y => 1 + min 1 (max 0 ((n : ℝ) * (f s - |y|)))
  have hq (n : ℕ) : Continuous (Function.uncurry (q n)) :=
    continuous_const.add (continuous_const.min (continuous_const.max
      (continuous_const.mul ((hf.comp continuous_fst).sub continuous_snd.abs))))
  have qb (n : ℕ) (s y : ℝ) : 1 ≤ q n s y ∧ q n s y ≤ r s y := by
    have lo : 0 ≤ min 1 (max 0 ((n : ℝ) * (f s - |y|))) :=
      le_min zero_le_one (le_max_left _ _)
    constructor
    · change 1 ≤ 1 + _
      linarith
    · by_cases h : |y| < f s
      · have hi := min_le_left 1 (max 0 ((n : ℝ) * (f s - |y|)))
        simp only [q, r, fixedBandRate, if_pos h]
        linarith
      · have hnon := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (sub_nonpos.mpr (le_of_not_gt h))
        simp [q, r, fixedBandRate, h, max_eq_left hnon]
  have eq (s y : ℝ) : ∀ᶠ n : ℕ in atTop, q n s y = r s y := by
    by_cases h : |y| < f s
    · have hp : 0 < f s - |y| := sub_pos.mpr h
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (f s - |y|))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have large := (div_le_iff₀ hp).mp (hN.le.trans hn')
      rw [show q n s y = 1 + min 1 (max 0 ((n : ℝ) * (f s - |y|))) from rfl,
        min_eq_left (large.trans (le_max_right _ _))]
      norm_num [r, fixedBandRate, h]
    · exact Eventually.of_forall fun n => by
        have hnon := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (sub_nonpos.mpr (le_of_not_gt h))
        simp [q, r, fixedBandRate, h, max_eq_left hnon]
  let w (n : ℕ) (s : ℝ) := r (T - s) (p.pos s) - q n (T - s) (p.pos s)
  have absr (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |r s y| ≤ 2 := by
    rw [abs_of_nonneg (zero_le_one.trans (rb s y).1)]
    exact (rb s y).2
  have absq (n : ℕ) (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |q n s y| ≤ 2 := by
    rw [abs_of_nonneg (zero_le_one.trans (qb n s y).1)]
    exact (qb n s y).2.trans (rb s y).2
  have ir := integrand_integrable hr absr hT.le p
  have iq (n : ℕ) := integrand_integrable (hq n).measurable (absq n) hT.le p
  have w_eq (n : ℕ) (s : ℝ) : w n s = integrand (q n) T p s - integrand r T p s := by
    dsimp [w, integrand]
    ring
  have wi (n : ℕ) : IntervalIntegrable (w n) volume 0 T := by
    exact (show w n = _ from funext (w_eq n)) ▸ (iq n).sub ir
  have w_nonneg (n : ℕ) (s : ℝ) : 0 ≤ w n s := sub_nonneg.mpr (qb n _ _).2
  have w_le (n : ℕ) (s : ℝ) : ‖w n s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (w_nonneg n s)]
    dsimp [w]
    linarith only [(rb (T - s) (p.pos s)).2, (qb n (T - s) (p.pos s)).1]
  have tend : Tendsto (fun n => ∫ s in (0 : ℝ)..T, w n s) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    have intOn (n : ℕ) : IntegrableOn (w n) (Icc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp (wi n)
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Icc 0 T)) (f := fun _ => (0 : ℝ)) (fun _ => 1)
        (fun n => (intOn n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (w_le n))
        (Eventually.of_forall fun s => by
          have h : (fun n => w n s) =ᶠ[atTop] fun _ => (0 : ℝ) :=
            (eq (T - s) (p.pos s)).mono fun n hn => by simp [w, hn]
          exact tendsto_const_nhds.congr' h.symm))
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨q n, p, hq n, qb n, rfl, rfl, ?_⟩
  intro a b ha hab hb
  have sub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hab, uIcc_of_le hT.le]
    exact Icc_subset_Icc ha hb
  have small : (∫ s in a..b, w n s) ≤ ∫ s in (0 : ℝ)..T, w n s := by
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp (wi n))
      (Eventually.of_forall (w_nonneg n)) (Filter.Eventually.of_forall (Icc_subset_Icc ha hb))
  have diff : (∫ s in a..b, w n s) = cost (q n) T p b - cost (q n) T p a -
      (cost r T p b - cost r T p a) := by
    simp_rw [w_eq]
    rw [intervalIntegral.integral_sub ((iq n).mono_set sub) (ir.mono_set sub)]
    change action (q n) T p a b - action r T p a b = _
    rw [action_eq (iq n) ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩,
      action_eq ir ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩]
  linarith only [hn, small, diff]

/-- The specific 2/1 environment with half-width equal to the capped distance to C. -/
noncomputable def cantorBandRate (C : Set ℝ) : Growth :=
  fixedBandRate (fun s => min 1 (Metric.infDist s C))

/-- The reversed-time log-density lower bound for the 2/1 Cantor band.
The estimate applies to any set of contact times through its distance function. -/
theorem cantor_band_lower_bound (C : Set ℝ)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c₁ : ℝ)
    (hc : cutoffValue (cantorBandRate C) κ t x < (c₁ : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop, tapeLaw (cantorBandRate C) ν (κ / Real.log (K : ℝ)) d h
        {ω | (c₁ : EReal) < logDensity κ d h t x K ω} < ENNReal.ofReal η :=
  fixed_band_lower_bound _ (continuous_const.min (Metric.continuous_infDist_pt C))
    κ hκ t ht x c₁ hc η hη

end Lip2105

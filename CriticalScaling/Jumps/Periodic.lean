import CriticalScaling.Jumps.Jumps

/-! The formula for shiftable spatial rates and for the periodic example (1.10). -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

theorem conclusion_of_bounds (r : Growth) (hr : Measurable (Function.uncurry r)) (R : ℝ)
    (hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (upB : ∀ κ : ℝ, 0 < κ → ∀ t : ℝ, 0 < t → ∀ x c0 : ℝ,
      (c0 : EReal) < cutoffValue r κ t x → ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
        ∀ ν : OffspringLaw, ValidOffspring ν dt →
        ∀ᶠ K : ℕ in atTop,
          tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
            {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η)
    (lowB : ∀ κ : ℝ, 0 < κ → ∀ t : ℝ, 0 < t → ∀ x c1 : ℝ,
      cutoffValue r κ t x < (c1 : EReal) → ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
        ∀ ν : OffspringLaw, ValidOffspring ν dt →
        ∀ᶠ K : ℕ in atTop,
          tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
            {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η) :
    Conclusion r := by
  intro κ hκ t ht x v
  refine ⟨fun hk => ?_, fun U hU η hη => ?_⟩
  · rcases value_dichotomy hr hB hκ ht x with h | h
    · exact absurd hk (not_le.mpr h)
    · exact h
  have stop : IsStoppingRule t (fun _ => 0) :=
    ⟨fun _ => ⟨le_rfl, ht⟩, fun _ _ _ _ _ _ => rfl⟩
  have nonneg : (0 : EReal) ≤ v := by
    show (0 : EReal) ≤ cutoffValue r κ t x
    unfold cutoffValue
    refine le_trans ?_ (le_sSup (show _ ∈ Set.range _ from ⟨⟨fun _ => 0, stop⟩, rfl⟩))
    refine le_sInf ?_
    rintro w ⟨z, _, _, _, rfl⟩
    simp [action]
  rcases eq_or_lt_of_le ht with t0 | tpos
  · -- time zero is deterministic
    subst t0
    refine ⟨1, one_pos, fun dt dx _ _ dx0 _ ν _ => ?_⟩
    have ev : ∀ᶠ K : ℕ in atTop, ∀ ω : Tape, logDensity κ dt dx 0 x K ω = v := by
      have small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ if x = 0 then 1 else |x| / (2 * dx) := by
        refine ev_le ?_
        split
        · exact one_pos
        · rename_i h
          exact div_pos (abs_pos.mpr h) (by linarith)
      filter_upwards [(eps_tendsto hκ).eventually small, eventually_ge_atTop 2]
        with K hs hK ω
      set ε := κ / Real.log (K : ℝ) with hε
      have ε0 : 0 < ε := hs.1
      have Kpos : (0 : ℝ) < K := by
        have : 0 < K := by omega
        exact_mod_cast this
      have k0 : ⌊(0 : ℝ) / (ε * dt)⌋₊ = 0 := by simp
      by_cases hx : x = 0
      · have value : v = 0 := by
          refine le_antisymm ?_ nonneg
          show cutoffValue r κ 0 x ≤ 0
          unfold cutoffValue
          apply sSup_le
          rintro w ⟨⟨τ, hτ⟩, rfl⟩
          set zp : Path := pwPath 1 0 (fun _ => 0) with hzp
          have flat : ∀ s, zp.pos s = 0 := by
            intro s
            have : ∀ u, slope 1 0 (fun _ => (0 : ℝ)) u = 0 := by
              intro u; unfold slope; split <;> simp
            show (0 : ℝ) + ∫ u in (0 : ℝ)..s, slope 1 0 (fun _ => (0 : ℝ)) u = 0
            simp [this]
          have τ0 : τ zp = 0 := le_antisymm (hτ.1 zp).2 (hτ.1 zp).1
          refine sInf_le ⟨zp, by rw [flat, hx], flat 0, fun a ha => ?_, ?_⟩
          · change a ∈ Icc 0 (τ zp) at ha
            show action r 0 zp a (τ zp) < κ
            rw [τ0] at ha ⊢
            have : a = 0 := le_antisymm ha.2 ha.1
            simpa [this, action] using hκ
          · show (0 : EReal) = (action r 0 zp 0 (τ zp) : EReal)
            rw [τ0]; simp [action]
        have count : (population K ω 0).count (0 : ℤ) = K := by simp [population]
        have i0 : ⌊x / (ε * dx)⌋ = 0 := by rw [hx]; simp
        have ne : (population K ω ⌊(0 : ℝ) / (κ / Real.log K * dt)⌋₊).count
            ⌊x / (κ / Real.log K * dx)⌋ ≠ 0 := by
          rw [← hε, k0, i0, count]; omega
        rw [logDensity_eq ne, value, ← hε, k0, i0, count, div_self Kpos.ne']
        simp
      · have value : v = ⊤ := by
          show cutoffValue r κ 0 x = ⊤
          unfold cutoffValue
          apply top_le_iff.mp
          refine le_trans ?_ (le_sSup (show _ ∈ Set.range _ from ⟨⟨fun _ => 0, stop⟩, rfl⟩))
          refine le_sInf ?_
          rintro w ⟨z, h0, h1, _, _⟩
          exact absurd (h0.symm.trans h1) hx
        have bound := hs.2
        rw [if_neg hx, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * dx)] at bound
        have i0 : ⌊x / (ε * dx)⌋ ≠ 0 := by
          intro h
          rw [Int.floor_eq_zero_iff] at h
          have εdx : 0 < ε * dx := mul_pos ε0 dx0
          have a := h.1
          have b := h.2
          rw [le_div_iff₀ εdx, zero_mul] at a
          rw [div_lt_one εdx] at b
          rw [abs_of_nonneg a] at bound
          nlinarith
        have count : (population K ω 0).count ⌊x / (ε * dx)⌋ = 0 := by
          simp only [population, List.count_replicate]
          rw [if_neg]
          simpa using Ne.symm i0
        rw [value]
        unfold logDensity
        simp only [← hε, k0, count, if_true]
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp ev
    refine ⟨K1, fun K hK => ?_⟩
    have empty : {ω : Tape | logDensity κ dt dx 0 x K ω ∉ U} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
      rw [hK1 K (le_trans (le_max_right _ _) hK) ω]
      exact mem_of_mem_nhds hU
    rw [empty, measure_empty]
    exact ENNReal.ofReal_pos.mpr hη
  rcases eq_or_ne v ⊤ with top | ntop
  · rw [top] at hU
    obtain ⟨a, ha⟩ := EReal.mem_nhds_top_iff.mp hU
    have below : ((a + 1 : ℝ) : EReal) < cutoffValue r κ t x := by
      show _ < v
      rw [top]; exact EReal.coe_lt_top _
    obtain ⟨δ, δ0, H⟩ := upB κ hκ t tpos x (a + 1) below η hη
    refine ⟨δ, δ0, fun dt dx h1 h2 h3 h4 ν hν => ?_⟩
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp (H dt dx h1 h2 h3 h4 ν hν)
    refine ⟨K1, fun K hK => lt_of_le_of_lt (measure_mono fun ω hω => ?_)
      (hK1 K (le_trans (le_max_right _ _) hK))⟩
    show logDensity κ dt dx t x K ω < ((a + 1 : ℝ) : EReal)
    have le : logDensity κ dt dx t x K ω ≤ (a : EReal) :=
      not_lt.mp fun c => hω (ha c)
    exact lt_of_le_of_lt le (EReal.coe_lt_coe_iff.mpr (by linarith))
  · have nbot : v ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero nonneg)
    set a := v.toReal with ha
    have va : v = (a : EReal) := (EReal.coe_toReal ntop nbot).symm
    rw [va, EReal.nhds_coe] at hU
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hU)
    have low : ((a - ρ / 2 : ℝ) : EReal) < cutoffValue r κ t x := by
      show _ < v
      rw [va]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have high : cutoffValue r κ t x < ((a + ρ / 2 : ℝ) : EReal) := by
      show v < _
      rw [va]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨δ1, δ10, H1⟩ := upB κ hκ t tpos x _ low (η / 2) (half_pos hη)
    obtain ⟨δ2, δ20, H2⟩ := lowB κ hκ t tpos x _ high (η / 2) (half_pos hη)
    refine ⟨min δ1 δ2, lt_min δ10 δ20, fun dt dx h1 h2 h3 h4 ν hν => ?_⟩
    have a1 := H1 dt dx h1 (lt_of_lt_of_le h2 (min_le_left _ _)) h3
      (lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le)) ν hν
    have a2 := H2 dt dx h1 (lt_of_lt_of_le h2 (min_le_right _ _)) h3
      (lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le)) ν hν
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp (a1.and a2)
    refine ⟨K1, fun K hK => ?_⟩
    obtain ⟨b1, b2⟩ := hK1 K (le_trans (le_max_right _ _) hK)
    have cover : {ω : Tape | logDensity κ dt dx t x K ω ∉ U}
        ⊆ {ω | logDensity κ dt dx t x K ω < ((a - ρ / 2 : ℝ) : EReal)}
          ∪ {ω | ((a + ρ / 2 : ℝ) : EReal) < logDensity κ dt dx t x K ω} := by
      intro ω hω
      by_contra c
      rw [mem_union, not_or] at c
      have l1 : ((a - ρ / 2 : ℝ) : EReal) ≤ logDensity κ dt dx t x K ω := not_lt.mp c.1
      have l2 : logDensity κ dt dx t x K ω ≤ ((a + ρ / 2 : ℝ) : EReal) := not_lt.mp c.2
      have nt : logDensity κ dt dx t x K ω ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt l2 (EReal.coe_lt_top _))
      have nb : logDensity κ dt dx t x K ω ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) l1)
      set L := (logDensity κ dt dx t x K ω).toReal with hL
      have eL : logDensity κ dt dx t x K ω = (L : EReal) := (EReal.coe_toReal nt nb).symm
      rw [eL, EReal.coe_le_coe_iff] at l1 l2
      have ball : L ∈ Metric.ball a ρ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      apply hω
      rw [eL]
      exact hρ ball
    refine lt_of_le_of_lt (measure_mono cover) (lt_of_le_of_lt (measure_union_le _ _) ?_)
    have split : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; congr 1; ring
    rw [split]
    exact ENNReal.add_lt_add b1 b2

/-- The formula for every shiftable spatial rate. -/
theorem jump_solution {ρ : ℝ → ℝ} {r0 R : ℝ} (hm : Measurable ρ) (r00 : 0 < r0)
    (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) (sh : Shiftable ρ r0 R) :
    Conclusion (fun _ y => ρ y) :=
  conclusion_of_bounds _ (spatial_measurable hm) R
    (fun _ _ y => abs_le.mpr ⟨by linarith [(hb y).1, (hb y).2], (hb y).2⟩)
    (fun κ hκ t ht x c0 hc η hη => jump_upper hm r00 hb sh κ hκ t ht x c0 hc η hη)
    (fun κ hκ t ht x c1 hc η hη => jump_lower hm r00 hb sh κ hκ t ht x c1 hc η hη)

/-- Equation (1.10): `μp` on `[0, 1/2)` and `μm` on `[1/2, 1)`, with period one. -/
def periodicRate (μm μp : ℝ) (y : ℝ) : ℝ := if Int.fract y < 1 / 2 then μp else μm

lemma periodicRate_measurable (μm μp : ℝ) : Measurable (periodicRate μm μp) := by
  unfold periodicRate
  exact Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

/-- The displacement `δ cos` carries every point near the high set into it. -/
lemma push_sine {a δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 20) (h : -δ < Real.sin a) :
    δ ≤ Real.sin (a + 2 * Real.pi * δ * Real.cos a) := by
  have pi3 := Real.pi_gt_three
  have pi4 : Real.pi < 3.15 := Real.pi_lt_d2
  set k := 2 * Real.pi * δ with hk
  have k0 : 0 < k := by positivity
  have k1 : k ≤ 0.315 := by
    have := mul_le_mul pi4.le δ1 δ0.le (by norm_num : (0 : ℝ) ≤ 3.15)
    rw [hk]; nlinarith only [this]
  have k6 : 6 * δ ≤ k := by
    have := mul_le_mul_of_nonneg_right pi3.le δ0.le
    rw [hk]; linarith
  set c := Real.cos a with hc
  set b := k * c with hb
  have c1 : |c| ≤ 1 := Real.abs_cos_le_one a
  have bk : |b| ≤ k := by
    rw [hb, abs_mul, abs_of_pos k0]
    exact mul_le_of_le_one_right k0.le c1
  by_cases big : 1 / 2 ≤ Real.sin a
  · have lip := Real.lipschitzWith_sin.dist_le_mul (a + b) a
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] at lip
    have := (abs_le.mp (le_trans lip (le_trans bk k1))).1
    linarith
  have small : Real.sin a < 1 / 2 := not_le.mp big
  have c2 : 3 / 4 ≤ c ^ 2 := by
    have s := Real.sin_sq_add_cos_sq a
    have : Real.sin a ^ 2 ≤ 1 / 4 := by
      nlinarith only [small, h, δ1]
    rw [← hc] at s; linarith
  have cosb : 0 ≤ Real.cos b := by
    refine Real.cos_nonneg_of_mem_Icc (abs_le.mp ?_)
    linarith
  have first : -δ ≤ Real.sin a * Real.cos b := by
    rcases le_total 0 (Real.sin a) with s | s
    · linarith [mul_nonneg s cosb]
    · have := mul_le_mul_of_nonpos_left (Real.cos_le_one b) s
      linarith
  have second : 4 * δ ≤ c * Real.sin b := by
    have cne : c ≠ 0 := by
      intro z; rw [z] at c2; norm_num at c2
    set x := k * |c| with hx
    have x0 : 0 < x := mul_pos k0 (abs_pos.mpr cne)
    have xk : x ≤ k := mul_le_of_le_one_right k0.le c1
    have sx : 0.98 * x ≤ Real.sin x := by
      have s := Real.sin_gt_sub_cube x0
      have x1 : x ≤ 0.315 := le_trans xk k1
      have x2 : x ^ 2 ≤ 0.1 := by nlinarith only [x0, x1]
      have x3 := mul_le_mul_of_nonneg_left x2 x0.le
      nlinarith only [s, x3, x0]
    have odd : c * Real.sin b = |c| * Real.sin x := by
      rcases le_total 0 c with s | s
      · rw [hx, hb, abs_of_nonneg s]
      · rw [hx, hb, abs_of_nonpos s, mul_neg, Real.sin_neg]; ring
    have m := mul_le_mul_of_nonneg_left sx (abs_nonneg c)
    have sq : |c| * (0.98 * x) = 0.98 * k * c ^ 2 := by
      rw [hx, ← sq_abs c]; ring
    have m2 := mul_le_mul_of_nonneg_left c2 (show (0 : ℝ) ≤ 0.98 * k by positivity)
    rw [odd]
    linarith
  rw [Real.sin_add]
  linarith

theorem periodic_shiftable {μm μp : ℝ} (h : μm ≤ μp) :
    Shiftable (periodicRate μm μp) μm μp := by
  have two : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine ⟨fun y => Real.cos (2 * Real.pi * y),
    fun y => -Real.sin (2 * Real.pi * y) * (2 * Real.pi), 2 * Real.pi, 1 / 20, two,
    by norm_num, fun y => ?_, by fun_prop, fun y => Real.abs_cos_le_one _, fun y => ?_,
    fun δ δ0 δ1 => ?_⟩
  · have := ((hasDerivAt_id y).const_mul (2 * Real.pi)).cos
    simpa using this
  · rw [abs_mul, abs_neg, abs_of_nonneg two]
    exact mul_le_of_le_one_left two (Real.abs_sin_le_one _)
  set clamp : ℝ → ℝ := fun z => max 0 (min 1 z) with hcl
  have c0 : ∀ z, 0 ≤ clamp z := fun z => le_max_left _ _
  have c1 : ∀ z, clamp z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  have cz : ∀ z, z ≤ 0 → clamp z = 0 := fun z hz =>
    max_eq_left (le_trans (min_le_right _ _) hz)
  have co : ∀ z, 1 ≤ z → clamp z = 1 := fun z hz => by
    simp only [hcl]; rw [min_eq_left hz, max_eq_right zero_le_one]
  have ccont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have d0 : 0 ≤ μp - μm := by linarith
  refine ⟨fun y => μm + (μp - μm) * clamp (Real.sin (2 * Real.pi * y) / δ),
    fun y => μm + (μp - μm) * clamp (1 + Real.sin (2 * Real.pi * y) / δ), ?_, ?_,
    fun y => ?_, fun y => ?_⟩
  · exact continuous_const.add (continuous_const.mul
      (ccont.comp (by fun_prop)))
  · exact continuous_const.add (continuous_const.mul
      (ccont.comp (by fun_prop)))
  · have per : Real.sin (2 * Real.pi * y) = Real.sin (2 * Real.pi * Int.fract y) := by
      have e : 2 * Real.pi * y
          = 2 * Real.pi * Int.fract y + (⌊y⌋ : ℝ) * (2 * Real.pi) := by
        rw [Int.fract]; ring
      rw [e, Real.sin_add_int_mul_two_pi]
    have f0 := Int.fract_nonneg y
    have f1 := (Int.fract_lt_one y).le
    have lo : ∀ z : ℝ, μm ≤ μm + (μp - μm) * clamp z := fun z =>
      le_add_of_nonneg_right (mul_nonneg d0 (c0 z))
    have hi : ∀ z : ℝ, μm + (μp - μm) * clamp z ≤ μp := fun z => by
      have := mul_le_of_le_one_right d0 (c1 z)
      linarith
    refine ⟨lo _, ?_, ?_, hi _⟩
    · unfold periodicRate
      split
      · exact hi _
      · rename_i hf
        have s : Real.sin (2 * Real.pi * y) ≤ 0 := by
          have a : Real.pi ≤ 2 * Real.pi * Int.fract y := by
            have := mul_le_mul_of_nonneg_left (not_lt.mp hf) two
            linarith
          have b : 2 * Real.pi * Int.fract y ≤ 2 * Real.pi :=
            mul_le_of_le_one_right two f1
          have n := Real.sin_nonneg_of_nonneg_of_le_pi
            (x := 2 * Real.pi * Int.fract y - Real.pi) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at n
          rw [per]; linarith
        dsimp only
        rw [cz _ (div_nonpos_of_nonpos_of_nonneg s δ0.le), mul_zero, add_zero]
    · unfold periodicRate
      split
      · rename_i hf
        have s : 0 ≤ Real.sin (2 * Real.pi * y) := by
          rw [per]
          refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two f0) ?_
          have := mul_le_mul_of_nonneg_left hf.le two
          linarith
        have : 1 ≤ 1 + Real.sin (2 * Real.pi * y) / δ :=
          le_add_of_nonneg_right (div_nonneg s δ0.le)
        dsimp only
        rw [co _ this]; linarith
      · exact lo _
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ d0)
    by_cases s : Real.sin (2 * Real.pi * y) ≤ -δ
    · have : 1 + Real.sin (2 * Real.pi * y) / δ ≤ 0 := by
        have : Real.sin (2 * Real.pi * y) / δ ≤ -1 := by
          rw [div_le_iff₀ δ0]; linarith
        linarith
      dsimp only
      rw [cz _ this]; exact c0 _
    · have p := push_sine δ0 δ1 (not_le.mp s)
      have e : 2 * Real.pi * (y + δ * Real.cos (2 * Real.pi * y))
          = 2 * Real.pi * y + 2 * Real.pi * δ * Real.cos (2 * Real.pi * y) := by ring
      have : 1 ≤ Real.sin (2 * Real.pi * (y + δ * Real.cos (2 * Real.pi * y))) / δ := by
        rw [le_div_iff₀ δ0, one_mul, e]; exact p
      dsimp only
      rw [co _ this]; exact c1 _

/-- The formula of Section 1.2 for the periodic example (1.10), for every `κ`. -/
theorem periodic_solution (μm μp : ℝ) (h0 : 0 < μm) (h : μm ≤ μp) :
    Conclusion (fun _ y => periodicRate μm μp y) :=
  jump_solution (periodicRate_measurable μm μp) h0
    (fun y => by unfold periodicRate; split <;> constructor <;> linarith)
    (periodic_shiftable h)

end

end Lip2105

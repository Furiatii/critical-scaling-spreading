import CriticalScaling.Continuous.UpperCore
import CriticalScaling.Continuous.LowerCore

/-! The formula for every continuous rate bounded between positive constants. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

theorem upper_bound_cont (r : Growth) (hr : Measurable (Function.uncurry r))
    (cr : ContinuousRate r) (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 : ℝ)
    (hc : (c0 : EReal) < cutoffValue r κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η := by
  obtain ⟨hcont, r0, R, r00, hbounds⟩ := cr
  have r0R : r0 ≤ R := le_trans (hbounds 0 le_rfl 0).1 (hbounds 0 le_rfl 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have rnn : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 ≤ r s y ∧ r s y ≤ R := fun s hs y =>
    ⟨le_trans r00.le (hbounds s hs y).1, (hbounds s hs y).2⟩
  obtain ⟨c2, c02, c2v⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have c02' : c0 < c2 := EReal.coe_lt_coe_iff.mp c02
  have E0 : 0 ≤ 2 * (κ + t * R) := by
    have := mul_nonneg ht.le R0.le
    linarith
  obtain ⟨ℓ, ℓ0, conc⟩ := concentration ht hκ R0.le E0 hr rnn
  obtain ⟨δ, δ0, core⟩ := upper_core κ hκ t ht x c0 c2 c02' r0 R r00 r0R ℓ ℓ0 η hη
  refine ⟨δ, δ0, fun dt dx d0 dδ h0 hδd ν hν => ?_⟩
  refine core r hr hcont hbounds dt dx d0 dδ h0 hδd r
    (fun s hs y => ⟨(hbounds s hs y).1, le_rfl⟩) ν hν
    (fun f f0 ft fE e eκ es ec weak final => ?_)
  have s00 : 0 < min (dt * r0 ^ 2 / 64) (1 / 4) :=
    lt_min (div_pos (mul_pos d0 (pow_pos r00 2)) (by norm_num)) (by norm_num)
  have sℓ := mul_pos s00 ℓ0
  obtain ⟨u, u0, ut, viable, bound⟩ := conc f fE e _ (c0 + e) s00.le (by linarith)
    (by linarith) weak final
  have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R := fun s hs y =>
    abs_le.mpr ⟨by linarith [(rnn s hs y).1, (rnn s hs y).2], (rnn s hs y).2⟩
  have val := value_le ht.le (integrand_integrable hr hB ht.le) u (u0.trans f0)
    (ut.trans ft) viable bound
  have lt : c0 + e < c2 := by linarith
  exact absurd (lt_of_lt_of_le c2v (le_trans val (EReal.coe_le_coe_iff.mpr lt.le)))
    (lt_irrefl _)

theorem lower_bound_cont (r : Growth) (hr : Measurable (Function.uncurry r))
    (cr : ContinuousRate r) (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue r κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η := by
  obtain ⟨δ, δ0, core⟩ := lower_core r hr cr κ hκ t ht x c1 hc η hη
  exact ⟨δ, δ0, fun dt dx d0 dδ h0 hδd ν hν =>
    core dt dx d0 dδ h0 hδd ν hν r (fun _ _ _ => le_rfl)⟩

/-- The conclusion of `main`, for every continuous rate bounded between positive constants. -/
def ContinuousStatement : Prop :=
  ∀ r : Growth, Measurable (Function.uncurry r) → ContinuousRate r →
  ∀ κ : ℝ, 0 < κ →
  ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
    let v := cutoffValue r κ t x
    ((κ : EReal) ≤ v → v = ⊤) ∧
    ∀ U ∈ 𝓝 v, ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
        ∀ ν : OffspringLaw, ValidOffspring ν dt →
        ∃ K₀ : ℕ, ∀ K : ℕ, max 2 K₀ ≤ K →
          tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
            {ω | logDensity κ dt dx t x K ω ∉ U} < ENNReal.ofReal η

theorem continuous_solution : ContinuousStatement := by
  intro r hr cr κ hκ t ht x v
  have cr' := cr
  obtain ⟨_, r0, R, r00, hbounds⟩ := cr'
  have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R := by
    intro s hs y
    have := hbounds s hs y
    rw [abs_le]; constructor <;> linarith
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
    obtain ⟨δ, δ0, H⟩ := upper_bound_cont r hr cr κ hκ t tpos x (a + 1) below η hη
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
    obtain ⟨δ1, δ10, H1⟩ := upper_bound_cont r hr cr κ hκ t tpos x _ low (η / 2) (half_pos hη)
    obtain ⟨δ2, δ20, H2⟩ := lower_bound_cont r hr cr κ hκ t tpos x _ high (η / 2) (half_pos hη)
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

end

end Lip2105

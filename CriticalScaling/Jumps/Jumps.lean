import CriticalScaling.Continuous.Continuous
import CriticalScaling.Jumps.Shift

/-! The formula of Section 1.2 for spatial rates with jumps, including the periodic
example (1.10). -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- The conclusion of `main` for one rate. -/
def Conclusion (r : Growth) : Prop :=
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

/-- Spatial rates whose jumps can be escaped by a small smooth displacement `ψ`: there are
continuous rates below and above `ρ` with the upper one at `y` no larger than the lower one
at the displaced point. -/
def Shiftable (ρ : ℝ → ℝ) (r0 R : ℝ) : Prop :=
  ∃ (ψ ψ' : ℝ → ℝ) (L δ0 : ℝ), 0 ≤ L ∧ 0 < δ0 ∧
    (∀ y, HasDerivAt ψ (ψ' y) y) ∧ Measurable ψ' ∧ (∀ y, |ψ y| ≤ 1) ∧ (∀ y, |ψ' y| ≤ L) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∃ qm qp : ℝ → ℝ, Continuous qm ∧ Continuous qp ∧
      (∀ y, r0 ≤ qm y ∧ qm y ≤ ρ y ∧ ρ y ≤ qp y ∧ qp y ≤ R) ∧
      ∀ y, qp y ≤ qm (y + δ * ψ y)

lemma spatial_measurable {q : ℝ → ℝ} (h : Measurable q) :
    Measurable (Function.uncurry fun _ y : ℝ => q y) := h.comp measurable_snd

lemma spatial_integrable {q : ℝ → ℝ} (h : Measurable q) {R : ℝ}
    (b : ∀ y, 0 ≤ q y ∧ q y ≤ R) {t : ℝ} (ht : 0 ≤ t) (z : Path) :
    IntervalIntegrable (integrand (fun _ y => q y) t z) volume 0 t :=
  integrand_integrable (spatial_measurable h) (B := R)
    (fun _ _ y => abs_le.mpr ⟨by linarith [(b y).1, (b y).2], (b y).2⟩) ht z

/-- A continuous lower and upper approximation with a common spatial displacement at
every time. The rate and its approximations may vary in time. -/
def GrowthShiftable (r : Growth) (r0 R : ℝ) : Prop :=
  ∃ (ψ ψ' : ℝ → ℝ) (L δ0 : ℝ), 0 ≤ L ∧ 0 < δ0 ∧
    (∀ y, HasDerivAt ψ (ψ' y) y) ∧ Measurable ψ' ∧ (∀ y, |ψ y| ≤ 1) ∧ (∀ y, |ψ' y| ≤ L) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∃ qm qp : Growth,
      Continuous (Function.uncurry qm) ∧ Continuous (Function.uncurry qp) ∧
      (∀ s y, r0 ≤ qm s y ∧ qm s y ≤ r s y ∧ r s y ≤ qp s y ∧ qp s y ≤ R) ∧
      ∀ s y, qp s y ≤ qm s (y + δ * ψ y)

theorem Shiftable.growthShiftable {ρ : ℝ → ℝ} {r0 R : ℝ} (sh : Shiftable ρ r0 R) :
    GrowthShiftable (fun _ y => ρ y) r0 R := by
  obtain ⟨ψ, ψ', L, δ0, L0, δ00, hψ, hψm, hψ1, hψL, approx⟩ := sh
  refine ⟨ψ, ψ', L, δ0, L0, δ00, hψ, hψm, hψ1, hψL, fun δ hδ hδ0 => ?_⟩
  obtain ⟨qm, qp, hqm, hqp, hb, hshift⟩ := approx δ hδ hδ0
  exact ⟨fun _ y => qm y, fun _ y => qp y,
    hqm.comp continuous_snd, hqp.comp continuous_snd, fun _ => hb, fun _ => hshift⟩

/-- A family of path comparisons that preserves endpoints and controls all interval costs. -/
def PathCostTransfer (q p : Growth) (t x E μ : ℝ) : Prop :=
  ∀ f : Path, f.pos 0 = x → energy f t ≤ E →
    ∃ g : Path, g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧ energy g t ≤ E + μ ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
        cost p t g b - cost p t g a ≤ cost q t f b - cost q t f a + μ

/-- Continuous upper and lower approximations whose costs can be transferred
through the original growth rate. The approximations may depend on the energy bound. -/
def GrowthPathSandwich (r : Growth) (r0 R : ℝ) : Prop :=
  ∀ t x E μ : ℝ, 0 < t → 0 ≤ E → 0 < μ →
    ∃ qm qp : Growth, Continuous (Function.uncurry qm) ∧ Continuous (Function.uncurry qp) ∧
      (∀ s y, r0 ≤ qm s y ∧ qm s y ≤ r s y ∧ r s y ≤ qp s y ∧ qp s y ≤ R) ∧
      PathCostTransfer qp r t x E μ ∧ PathCostTransfer r qm t x E μ

theorem GrowthShiftable.pathSandwich {r : Growth} {r0 R : ℝ}
    (sh : GrowthShiftable r r0 R) (hpos : 0 < r0) (hr : Measurable (Function.uncurry r)) :
    GrowthPathSandwich r r0 R := by
  intro t x E μ ht hE hμ
  obtain ⟨ψ, ψ', L, δ0, L0, hδ0, hψ, hψm, hψ1, hψL, approx⟩ := sh
  obtain ⟨qm, qp, _, _, b, _⟩ := approx δ0 hδ0 le_rfl
  have hR : 0 ≤ R := hpos.le.trans ((b 0 0).1.trans
    ((b 0 0).2.1.trans ((b 0 0).2.2.1.trans (b 0 0).2.2.2)))
  obtain ⟨δ, hδ, hδ', shift⟩ := shift_growth_path L0 hψ hψm hψ1 hψL ht hR hE hμ hδ0
  obtain ⟨qm, qp, qmc, qpc, hb, hmove⟩ := approx δ hδ hδ'
  have bl (s y : ℝ) : 0 ≤ qm s y ∧ qm s y ≤ R := by
    have h := hb s y
    exact ⟨hpos.le.trans h.1, h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  have bu (s y : ℝ) : 0 ≤ qp s y ∧ qp s y ≤ R := by
    have h := hb s y
    exact ⟨(bl s y).1.trans (h.2.1.trans h.2.2.1), h.2.2.2⟩
  have br (s y : ℝ) : 0 ≤ r s y ∧ r s y ≤ R :=
    ⟨(bl s y).1.trans (hb s y).2.1, (hb s y).2.2.1.trans (bu s y).2⟩
  refine ⟨qm, qp, qmc, qpc, hb, fun f _ fE => ?_, fun f _ fE => ?_⟩
  · apply shift qp r qpc.measurable hr bu br _ f fE
    intro s y
    exact (hmove s y).trans (hb s (y + δ * ψ y)).2.1
  · apply shift r qm hr qmc.measurable br bl _ f fE
    intro s y
    exact (hb s y).2.2.1.trans (hmove s y)

theorem path_sandwich_upper {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (hb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (sandwich : GrowthPathSandwich r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 : ℝ)
    (hc : (c0 : EReal) < cutoffValue r κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η := by
  have r0R : r0 ≤ R := le_trans (hb 0 0).1 (hb 0 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have rb : ∀ s y, 0 ≤ r s y ∧ r s y ≤ R := fun s y => ⟨le_trans r00.le (hb s y).1, (hb s y).2⟩
  obtain ⟨c2, c02, c2v⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have c02' : c0 < c2 := EReal.coe_lt_coe_iff.mp c02
  set E : ℝ := 2 * (κ + t * R) with hE
  have E0 : 0 ≤ E := by
    have := mul_nonneg ht.le R0.le
    rw [hE]; linarith
  obtain ⟨ℓ, ℓ0, conc⟩ := concentration (r := r) ht hκ R0.le
    (show 0 ≤ E + 1 by linarith) (hm) (fun s _ y => rb s y)
  obtain ⟨δ, δpos, core⟩ := upper_core κ hκ t ht x c0 c2 c02' r0 R r00 r0R ℓ ℓ0 η hη
  refine ⟨δ, δpos, fun dt dx d0 dδ h0 hδd ν hν => ?_⟩
  set s0 : ℝ := min (dt * r0 ^ 2 / 64) (1 / 4) with hs0
  have s00 : 0 < s0 :=
    lt_min (div_pos (mul_pos d0 (pow_pos r00 2)) (by norm_num)) (by norm_num)
  set μ : ℝ := min (min (s0 * ℓ / 4) 1) (min (κ / 16) ((c2 - c0) / 4)) with hμ
  have μ0 : 0 < μ :=
    lt_min (lt_min (div_pos (mul_pos s00 ℓ0) (by norm_num)) one_pos)
      (lt_min (by linarith) (by linarith))
  have μ1 : μ ≤ s0 * ℓ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have μ2 : μ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have μ3 : μ ≤ κ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have μ4 : μ ≤ (c2 - c0) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨qm, qp, _, qpc, hq, transfer, _⟩ := sandwich t x E μ ht E0 μ0
  have qpb : ∀ s y, r0 ≤ qp s y ∧ qp s y ≤ R := fun s y =>
    ⟨le_trans (hq s y).1 (le_trans (hq s y).2.1 (hq s y).2.2.1), (hq s y).2.2.2⟩
  refine core qp qpc.measurable
    qpc.continuousOn (fun s _ y => qpb s y) dt dx d0 dδ h0 hδd
    r (fun s _ y => ⟨(hb s y).1, (hq s y).2.2.1⟩) ν hν
    (fun f f0 ft fE e eκ es ec weak final => ?_)
  obtain ⟨g, g0, gt, gE, gcost⟩ := transfer f f0 fE
  have weak' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost r t g b - cost r t g a
        ≤ κ + (e + μ) - s0 * (b - a) := by
    intro a b a0 ab bt
    have h1 := gcost a b a0 ab bt
    have h2 := weak a b a0 ab bt
    linarith
  have final' : ∀ s ∈ Icc (0 : ℝ) t, cost r t g s ≤ c0 + (e + μ) := by
    intro s hs
    have h1 := gcost 0 s le_rfl hs.1 hs.2
    have h2 := final s hs
    have z : ∀ (r' : Growth) (p : Path), cost r' t p 0 = 0 := fun r' p => by simp [cost]
    rw [z, z, sub_zero, sub_zero] at h1
    linarith
  have es' : e < s0 * ℓ / 2 := es
  obtain ⟨u, u0, ut, viable, bound⟩ := conc g (le_trans gE (by linarith)) (e + μ) s0
    (c0 + (e + μ)) s00.le (by linarith) (by linarith [mul_pos s00 ℓ0]) weak' final'
  have val := value_le ht.le (integrand_integrable hm
    (fun s _ y => abs_le.mpr ⟨by linarith [(rb s y).1], (rb s y).2⟩) ht.le) u
    (u0.trans (g0.trans f0)) (ut.trans (gt.trans ft)) viable bound
  have lt : c0 + (e + μ) < c2 := by linarith
  exact absurd (lt_of_lt_of_le c2v (le_trans val (EReal.coe_le_coe_iff.mpr lt.le)))
    (lt_irrefl _)

theorem path_sandwich_lower {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (hb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (sandwich : GrowthPathSandwich r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue r κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η := by
  have r0R : r0 ≤ R := le_trans (hb 0 0).1 (hb 0 0).2
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  have rb : ∀ s y, 0 ≤ r s y ∧ r s y ≤ R := fun s y => ⟨le_trans r00.le (hb s y).1, (hb s y).2⟩
  have hi := integrand_integrable hm
    (fun s _ y => abs_le.mpr ⟨by linarith [(rb s y).1], (rb s y).2⟩) ht.le
  have below : cutoffValue r κ t x < (κ : EReal) := by
    rcases value_dichotomy (r := r) (hm) (B := R)
      (fun s _ y => abs_le.mpr ⟨by linarith [(rb s y).1, (rb s y).2], (rb s y).2⟩) hκ ht.le x
      with h | h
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
  set F : ℝ → ℝ := cost r t f with hF
  have Fc : ContinuousOn F (Icc 0 t) := cost_continuous (hi f) ht.le
  -- a uniform margin
  obtain ⟨m, m0, mw, mf⟩ : ∃ m > 0,
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → F b - F a ≤ κ - m) ∧
        ∀ s ∈ Icc (0 : ℝ) t, F s ≤ c := by
    set T : Set (ℝ × ℝ) := (Icc 0 t ×ˢ Icc 0 t) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} with hT
    have Tc : IsCompact T :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    have Tne : T.Nonempty := ⟨(0, 0), ⟨⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, ht.le⟩⟩, le_refl (0 : ℝ)⟩⟩
    have cont : ContinuousOn (fun p : ℝ × ℝ => F p.2 - F p.1) T :=
      (Fc.comp continuousOn_snd fun p hp => hp.1.2).sub
        (Fc.comp continuousOn_fst fun p hp => hp.1.1)
    obtain ⟨p, hp, max⟩ := Tc.exists_isMaxOn Tne cont
    have strict : F p.2 - F p.1 < κ := viable p.1 p.2 hp.1.1.1 hp.2 hp.1.2.2
    refine ⟨κ - (F p.2 - F p.1), by linarith, fun a b a0 ab bt => ?_,
      fun s hs => (bound s hs).le⟩
    have mem : (a, b) ∈ T := ⟨⟨⟨a0, le_trans ab bt⟩, ⟨le_trans a0 ab, bt⟩⟩, ab⟩
    have := isMaxOn_iff.mp max _ mem
    simp only at this
    linarith
  set μ : ℝ := min (m / 2) ((c1 - c) / 2) with hμ
  have μ0 : 0 < μ := lt_min (half_pos m0) (by linarith)
  have μm : μ ≤ m / 2 := min_le_left _ _
  have μc : μ ≤ (c1 - c) / 2 := min_le_right _ _
  have E0 : 0 ≤ energy f t := by
    have := energy_mono f le_rfl ht.le
    rwa [energy_zero] at this
  obtain ⟨qm, qp, qmc, _, hq, _, transfer⟩ := sandwich t x (energy f t) μ ht E0 μ0
  have qmb : ∀ s y, r0 ≤ qm s y ∧ qm s y ≤ R := fun s y =>
    ⟨(hq s y).1, le_trans (hq s y).2.1 (hb s y).2⟩
  have qmb' : ∀ s y, 0 ≤ qm s y ∧ qm s y ≤ R := fun s y => ⟨le_trans r00.le (qmb s y).1, (qmb s y).2⟩
  obtain ⟨g, g0, gt, _, gcost⟩ := transfer f f0 le_rfl
  have z : ∀ (r' : Growth) (p : Path), cost r' t p 0 = 0 := fun r' p => by simp [cost]
  have gviable : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      cost qm t g b - cost qm t g a < κ := by
    intro a b a0 ab bt
    have h1 := gcost a b a0 ab bt
    have h2 := mw a b a0 ab bt
    simp only [hF] at h2
    linarith
  have gbound : ∀ s ∈ Icc (0 : ℝ) t, cost qm t g s ≤ c + μ := by
    intro s hs
    have h1 := gcost 0 s le_rfl hs.1 hs.2
    have h2 := mf s hs
    simp only [hF] at h2
    rw [z, z, sub_zero, sub_zero] at h1
    linarith
  have val := value_le ht.le (integrand_integrable qmc.measurable
    (fun s _ y => abs_le.mpr ⟨by linarith [(qmb' s y).1], (qmb' s y).2⟩) ht.le) g
    (g0.trans f0) (gt.trans ft) gviable gbound
  have lt : cutoffValue qm κ t x < (c1 : EReal) :=
    lt_of_le_of_lt val (EReal.coe_lt_coe_iff.mpr (by linarith))
  have cr : ContinuousRate qm :=
    ⟨qmc.continuousOn, r0, R, r00, fun s _ y => qmb s y⟩
  obtain ⟨δ, δpos, low⟩ := lower_core qm qmc.measurable
    cr κ hκ t ht x c1 lt η hη
  exact ⟨δ, δpos, fun dt dx d0 dδ h0 hδd ν hν =>
    low dt dx d0 dδ h0 hδd ν hν r (fun s _ y => (hq s y).2.1)⟩


theorem shiftable_growth_upper {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (hb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (sh : GrowthShiftable r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 : ℝ)
    (hc : (c0 : EReal) < cutoffValue r κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η :=
  path_sandwich_upper hm r00 hb (sh.pathSandwich r00 hm) κ hκ t ht x c0 hc η hη

theorem shiftable_growth_lower {r : Growth} {r0 R : ℝ} (hm : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (hb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (sh : GrowthShiftable r r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue r κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η :=
  path_sandwich_lower hm r00 hb (sh.pathSandwich r00 hm) κ hκ t ht x c1 hc η hη

theorem jump_upper {ρ : ℝ → ℝ} {r0 R : ℝ} (hm : Measurable ρ) (r00 : 0 < r0)
    (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) (sh : Shiftable ρ r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 : ℝ)
    (hc : (c0 : EReal) < cutoffValue (fun _ y => ρ y) κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw (fun _ y => ρ y) ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η :=
  shiftable_growth_upper (spatial_measurable hm) r00 (fun _ => hb)
    sh.growthShiftable κ hκ t ht x c0 hc η hη

theorem jump_lower {ρ : ℝ → ℝ} {r0 R : ℝ} (hm : Measurable ρ) (r00 : 0 < r0)
    (hb : ∀ y, r0 ≤ ρ y ∧ ρ y ≤ R) (sh : Shiftable ρ r0 R)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c1 : ℝ)
    (hc : cutoffValue (fun _ y => ρ y) κ t x < (c1 : EReal)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw (fun _ y => ρ y) ν (κ / Real.log (K : ℝ)) dt dx
          {ω | (c1 : EReal) < logDensity κ dt dx t x K ω} < ENNReal.ofReal η :=
  shiftable_growth_lower (spatial_measurable hm) r00 (fun _ => hb)
    sh.growthShiftable κ hκ t ht x c1 hc η hη

end

end Lip2105

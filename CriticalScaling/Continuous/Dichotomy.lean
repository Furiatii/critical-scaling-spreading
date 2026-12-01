import CriticalScaling.Model.Statement

/-! Positive side, Lipschitz rates: the target statement and its first conjunct.

`LipschitzStatement` is what a solution for Lipschitz rates must prove. It is NOT proved
here. This file proves `first_conjunct`: the cutoff dichotomy, for every measurable rate
that is bounded at nonnegative times. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology

noncomputable section

/-- Continuous, bounded away from zero and infinity, spatially Lipschitz on time windows. -/
def LipschitzRate (r : Growth) : Prop :=
  ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
  (∃ rMin rMax : ℝ, 0 < rMin ∧ ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, rMin ≤ r s y ∧ r s y ≤ rMax) ∧
  ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) T, ∀ y y' : ℝ,
    |r s y - r s y'| ≤ M * |y - y'|

/-- The conclusion of `main`, restricted to Lipschitz rates. Open in Lean. -/
def LipschitzStatement : Prop :=
  ∀ r : Growth, Measurable (Function.uncurry r) → LipschitzRate r →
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

section

variable (r : Growth) (t : ℝ)

def integrand (z : Path) (s : ℝ) : ℝ := (z.velocity s) ^ 2 / 2 - r (t - s) (z.pos s)

def cost (z : Path) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, integrand r t z u

variable {r t}

lemma velocity_integrable (z : Path) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable z.velocity volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
  exact (z.locallySquareIntegrable s hs).integrable (by norm_num)

lemma integrand_integrable (hr : Measurable (Function.uncurry r)) {B : ℝ}
    (hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ B) (ht : 0 ≤ t) (z : Path) :
    IntervalIntegrable (integrand r t z) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  have sq : IntegrableOn (fun s => (z.velocity s) ^ 2 / 2) (Icc 0 t) :=
    ((z.locallySquareIntegrable t ht).integrable_sq).div_const 2
  have vint : IntegrableOn z.velocity (Icc 0 t) :=
    (z.locallySquareIntegrable t ht).integrable (by norm_num)
  have cont : ContinuousOn (fun s => z.pos 0 + ∫ u in (0 : ℝ)..s, z.velocity u) (Icc 0 t) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t)
      (f := z.velocity) (μ := volume) (by rwa [uIcc_of_le ht])
    rwa [uIcc_of_le ht] at this
  have posm : AEMeasurable z.pos (volume.restrict (Icc 0 t)) := by
    refine (cont.aemeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (z.primitive s hs.1).symm
  have gm : AEMeasurable (fun s => r (t - s) (z.pos s)) (volume.restrict (Icc 0 t)) :=
    hr.comp_aemeasurable ((measurable_const.sub measurable_id).aemeasurable.prodMk posm)
  have growth : IntegrableOn (fun s => r (t - s) (z.pos s)) (Icc 0 t) := by
    refine Integrable.mono' (g := fun _ => B) (integrable_const B)
      gm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact hB _ (by linarith [hs.2]) _
  exact sq.sub growth

lemma action_eq {z : Path} (hi : IntervalIntegrable (integrand r t z) volume 0 t)
    {a b : ℝ} (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) :
    action r t z a b = cost r t z b - cost r t z a := by
  have sub : ∀ c ∈ Icc (0 : ℝ) t, IntervalIntegrable (integrand r t z) volume 0 c := by
    intro c hc
    refine hi.mono_set ?_
    rw [uIcc_of_le hc.1, uIcc_of_le (le_trans hc.1 hc.2)]
    exact Icc_subset_Icc le_rfl hc.2
  unfold action cost
  exact (intervalIntegral.integral_interval_sub_left (sub b hb) (sub a ha)).symm

lemma cost_continuous {z : Path} (hi : IntervalIntegrable (integrand r t z) volume 0 t)
    (ht : 0 ≤ t) : ContinuousOn (cost r t z) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t)
    (f := integrand r t z) (μ := volume) (by
      rw [uIcc_of_le ht]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi)
  rwa [uIcc_of_le ht] at this

/-- Two paths with the same positions on `[0,s]` have the same cost up to `s`. -/
lemma cost_congr {z w : Path} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u ∈ Icc (0 : ℝ) s, z.pos u = w.pos u) :
    ∀ u ∈ Icc (0 : ℝ) s, cost r t z u = cost r t w u := by
  set g : ℝ → ℝ := fun u => z.velocity u - w.velocity u with hg
  have gi : IntervalIntegrable g volume 0 s :=
    (velocity_integrable z hs).sub (velocity_integrable w hs)
  have zero : ∀ u ∈ Icc (0 : ℝ) s, (∫ v in (0 : ℝ)..u, g v) = 0 := by
    intro u hu
    have sub : ∀ q : Path, IntervalIntegrable q.velocity volume 0 u := fun q =>
      velocity_integrable q hu.1
    rw [hg, intervalIntegral.integral_sub (sub z) (sub w)]
    have e1 := z.primitive u hu.1
    have e2 := w.primitive u hu.1
    have e3 := h u hu
    have e4 := h 0 ⟨le_rfl, hs⟩
    linarith
  have vel : ∀ᵐ u : ℝ, u ∈ Ioo (0 : ℝ) s → z.velocity u = w.velocity u := by
    filter_upwards [gi.ae_hasDerivAt_integral] with u hu hmem
    have mem : u ∈ uIcc (0 : ℝ) s := by
      rw [uIcc_of_le hs]; exact Ioo_subset_Icc_self hmem
    have der := hu mem 0 (by simp)
    have der0 : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, g v) 0 u := by
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
      exact zero x (Ioo_subset_Icc_self hx)
    have := der.unique der0
    simp only [hg] at this
    linarith
  intro u hu
  unfold cost
  apply intervalIntegral.integral_congr_ae
  have ne : ∀ᵐ v : ℝ, v ≠ s := Measure.ae_ne volume s
  filter_upwards [vel, ne] with v hv hvs hmem
  rw [uIoc_of_le hu.1] at hmem
  have vs : v < s := lt_of_le_of_ne (le_trans hmem.2 hu.2) hvs
  unfold integrand
  rw [hv ⟨hmem.1, vs⟩, h v ⟨hmem.1.le, vs.le⟩]

variable (r t)

/-- Times at which some window ending there has cost at least `κ`. -/
def hits (κ : ℝ) (z : Path) : Set ℝ :=
  {s | s ∈ Icc 0 t ∧ ∃ a ∈ Icc 0 s, κ ≤ cost r t z s - cost r t z a}

open Classical in
def firstHit (κ : ℝ) (z : Path) : ℝ :=
  if (hits r t κ z).Nonempty then sInf (hits r t κ z) else t

variable {r t}

lemma hits_compact {κ : ℝ} {z : Path}
    (hc : ContinuousOn (cost r t z) (Icc 0 t)) : IsCompact (hits r t κ z) := by
  set Q : Set (ℝ × ℝ) := Icc 0 t ×ˢ Icc 0 t with hQ
  have closed1 : IsClosed (Q ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
    (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
  have cont : ContinuousOn (fun p : ℝ × ℝ => cost r t z p.2 - cost r t z p.1)
      (Q ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
    (hc.comp continuousOn_snd fun p hp => hp.1.2).sub
      (hc.comp continuousOn_fst fun p hp => hp.1.1)
  have closed2 := cont.preimage_isClosed_of_isClosed closed1 (isClosed_Ici (a := κ))
  have compact : IsCompact ((Q ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ∩
      (fun p : ℝ × ℝ => cost r t z p.2 - cost r t z p.1) ⁻¹' Ici κ) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed2 fun p hp => hp.1.1
  have image : hits r t κ z = Prod.snd '' ((Q ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ∩
      (fun p : ℝ × ℝ => cost r t z p.2 - cost r t z p.1) ⁻¹' Ici κ) := by
    ext s
    constructor
    · rintro ⟨hs, a, ha, hk⟩
      exact ⟨(a, s), ⟨⟨⟨⟨ha.1, le_trans ha.2 hs.2⟩, hs⟩, ha.2⟩, hk⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hab⟩, hk⟩, rfl⟩
      exact ⟨hb, a, ⟨ha.1, hab⟩, hk⟩
  rw [image]
  exact compact.image continuous_snd

lemma firstHit_isStoppingRule {κ : ℝ} (ht : 0 ≤ t)
    (hc : ∀ z : Path, ContinuousOn (cost r t z) (Icc 0 t)) :
    IsStoppingRule t (firstHit r t κ) := by
  have inmem : ∀ z : Path, (hits r t κ z).Nonempty →
      sInf (hits r t κ z) ∈ hits r t κ z := fun z h =>
    (hits_compact (hc z)).sInf_mem h
  constructor
  · intro z
    unfold firstHit
    split
    · rename_i h
      exact (inmem z h).1
    · exact ⟨ht, le_rfl⟩
  · intro z w s hs hτ hpos
    have eq := cost_congr (r := r) (t := t) hs.1 hpos
    have transfer : ∀ u ≤ s, (u ∈ hits r t κ z ↔ u ∈ hits r t κ w) := by
      intro u hu
      constructor
      · rintro ⟨hut, a, ha, hk⟩
        refine ⟨hut, a, ha, ?_⟩
        rwa [← eq u ⟨hut.1, hu⟩, ← eq a ⟨ha.1, le_trans ha.2 hu⟩]
      · rintro ⟨hut, a, ha, hk⟩
        refine ⟨hut, a, ha, ?_⟩
        rwa [eq u ⟨hut.1, hu⟩, eq a ⟨ha.1, le_trans ha.2 hu⟩]
    unfold firstHit at hτ ⊢
    by_cases hz : (hits r t κ z).Nonempty
    · rw [if_pos hz] at hτ ⊢
      have mz := inmem z hz
      have mw : sInf (hits r t κ z) ∈ hits r t κ w := (transfer _ hτ).mp mz
      have hw : (hits r t κ w).Nonempty := ⟨_, mw⟩
      rw [if_pos hw]
      have le1 : sInf (hits r t κ w) ≤ sInf (hits r t κ z) :=
        csInf_le (hits_compact (hc w)).bddBelow mw
      have back : sInf (hits r t κ w) ∈ hits r t κ z :=
        (transfer _ (le_trans le1 hτ)).mpr (inmem w hw)
      exact le_antisymm (csInf_le (hits_compact (hc z)).bddBelow back) le1
    · rw [if_neg hz] at hτ ⊢
      have hw : ¬ (hits r t κ w).Nonempty := by
        rintro ⟨u, hu⟩
        exact hz ⟨u, (transfer u (le_trans hu.1.2 hτ)).mpr hu⟩
      rw [if_neg hw]

/-- The variational value is below the cutoff or equal to `+∞`. -/
theorem value_dichotomy (hr : Measurable (Function.uncurry r)) {B : ℝ}
    (hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ B) {κ : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (x : ℝ) : cutoffValue r κ t x < (κ : EReal) ∨ cutoffValue r κ t x = ⊤ := by
  have hi : ∀ z : Path, IntervalIntegrable (integrand r t z) volume 0 t :=
    integrand_integrable hr hB ht
  have hc : ∀ z : Path, ContinuousOn (cost r t z) (Icc 0 t) := fun z =>
    cost_continuous (hi z) ht
  by_cases viable : ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t z b - cost r t z a < κ
  · left
    obtain ⟨z, h0, h1, hv⟩ := viable
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) (hc z)
    have zero : cost r t z 0 = 0 := by simp [cost]
    have mlt : cost r t z m < κ := by
      have := hv 0 m le_rfl hm.1 hm.2
      linarith
    have le : cutoffValue r κ t x ≤ (cost r t z m : EReal) := by
      unfold cutoffValue
      apply sSup_le
      rintro w ⟨⟨τ, hτ⟩, rfl⟩
      have hb := hτ.1 z
      have mem0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
      have val : action r t z 0 (τ z) = cost r t z (τ z) := by
        rw [action_eq (hi z) mem0 hb, zero, sub_zero]
      refine le_trans (sInf_le (show (action r t z 0 (τ z) : EReal) ∈ _ from ?_)) ?_
      · refine ⟨z, h0, h1, fun a ha => ?_, rfl⟩
        rw [action_eq (hi z) ⟨ha.1, le_trans ha.2 hb.2⟩ hb]
        exact hv a (τ z) ha.1 ha.2 hb.2
      · rw [val]
        exact EReal.coe_le_coe_iff.mpr (hmax hb)
    exact lt_of_le_of_lt le (EReal.coe_lt_coe_iff.mpr mlt)
  · right
    unfold cutoffValue
    apply top_le_iff.mp
    refine le_trans ?_ (le_sSup ⟨⟨firstHit r t κ, firstHit_isStoppingRule ht hc⟩, rfl⟩)
    apply le_sInf
    rintro v ⟨z, h0, h1, adm, rfl⟩
    exfalso
    apply viable
    refine ⟨z, h0, h1, fun a b ha hab hbt => ?_⟩
    by_contra hge
    have nonempty : (hits r t κ z).Nonempty :=
      ⟨b, ⟨le_trans ha hab, hbt⟩, a, ⟨ha, hab⟩, not_lt.mp hge⟩
    have mem := (hits_compact (hc z)).sInf_mem nonempty
    obtain ⟨hs, c, hcm, hk⟩ := mem
    have eqτ : firstHit r t κ z = sInf (hits r t κ z) := by
      unfold firstHit; rw [if_pos nonempty]
    have := adm c (show c ∈ Icc 0 (firstHit r t κ z) by rw [eqτ]; exact hcm)
    change action r t z c (firstHit r t κ z) < κ at this
    rw [eqτ, action_eq (hi z) ⟨hcm.1, le_trans hcm.2 hs.2⟩ hs] at this
    exact absurd this (not_lt.mpr hk)

end

/-- The first conjunct of the conclusion of `main`, under the hypotheses of `main`. -/
theorem first_conjunct (r : Growth) (hr : Measurable (Function.uncurry r))
    (good : GoodGrowthAt r 0) (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    (κ : EReal) ≤ cutoffValue r κ t x → cutoffValue r κ t x = ⊤ := by
  obtain ⟨rMin, rMax, rl, ru, zl, zu, hmin, hlt, h, _⟩ := good
  have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ rMax := by
    intro s hs y
    obtain ⟨_, _, _, _, hb⟩ := h 0
    obtain ⟨h1, h2, h3, h4⟩ := hb s hs y
    rw [abs_le]
    constructor <;> linarith
  intro hk
  rcases value_dichotomy hr hB hκ ht x with h | h
  · exact absurd h (not_lt.mpr hk)
  · exact h

end

end Lip2105

import CriticalScaling.Continuous.Dichotomy

/-! Exact recovery of the uncutoff stopping value at any point where its
value lies strictly below the cutoff minus a uniform bound on past growth. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

noncomputable section

private def uncutoffCosts (r : Growth) (t x : ℝ) (τ : Path → ℝ) : Set EReal :=
  {v | ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧ v = (action r t z 0 (τ z) : EReal)}

/-- The same stopping problem with the suffix-action constraint removed. -/
def uncutoffValue (r : Growth) (t x : ℝ) : EReal :=
  sSup (range fun τ : {τ : Path → ℝ // IsStoppingRule t τ} =>
    sInf (uncutoffCosts r t x τ.val))

theorem uncutoffValue_le_cutoffValue (r : Growth) (κ t x : ℝ) :
    uncutoffValue r t x ≤ cutoffValue r κ t x := by
  unfold uncutoffValue cutoffValue
  refine sSup_le ?_
  rintro _ ⟨τ, rfl⟩
  refine le_trans (le_sInf ?_) (le_sSup (mem_range_self τ))
  rintro _ ⟨z, hz0, hzt, _, rfl⟩
  exact sInf_le ⟨z, hz0, hzt, rfl⟩

private lemma stoppingRule_min {t : ℝ} {τ σ : Path → ℝ}
    (hτ : IsStoppingRule t τ) (hσ : IsStoppingRule t σ) :
    IsStoppingRule t (fun z => min (τ z) (σ z)) := by
  refine ⟨fun z => ⟨le_min (hτ.1 z).1 (hσ.1 z).1,
    (min_le_left _ _).trans (hτ.1 z).2⟩, ?_⟩
  intro z w s hs hz hagree
  have compare (u v : Path) (hu : min (τ u) (σ u) ≤ s)
      (h : ∀ a ∈ Icc (0 : ℝ) s, u.pos a = v.pos a) :
      min (τ v) (σ v) ≤ min (τ u) (σ u) := by
    rcases le_total (τ u) (σ u) with hle | hle
    · rw [min_eq_left hle] at hu ⊢
      exact (min_le_left _ _).trans_eq (hτ.2 u v s hs hu h).symm
    · rw [min_eq_right hle] at hu ⊢
      exact (min_le_right _ _).trans_eq (hσ.2 u v s hs hu h).symm
  have hw := compare z w hz hagree
  exact le_antisymm (compare w z (hw.trans hz) (fun a ha => (hagree a ha).symm)) hw

private lemma cost_lower_bound (r : Growth) {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    {z : Path} (hi : IntervalIntegrable (integrand r t z) volume 0 t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : -(t * R) ≤ cost r t z s := by
  have his := hi.mono_set (show uIcc (0 : ℝ) s ⊆ uIcc 0 t from by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hs.2)
  have h := intervalIntegral.integral_mono_on hs.1 (intervalIntegrable_const (c := -R)) his
    (fun u hu => by
      have hrate := (abs_le.mp (hb (t - u) (sub_nonneg.mpr (hu.2.trans hs.2)) (z.pos u))).2
      dsimp [integrand]
      linarith only [hrate, sq_nonneg (z.velocity u)])
  have hm := mul_le_mul_of_nonneg_right hs.2 hR
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  unfold cost
  linarith only [hm, h, mul_neg s R]

private lemma cutoffValue_le_of_uncutoff_lt (r : Growth)
    (hr : Measurable (Function.uncurry r)) {κ t x R m : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (hv : uncutoffValue r t x < (m : EReal)) (hm : m + t * R < κ) :
    cutoffValue r κ t x ≤ (m : EReal) := by
  classical
  have hi (z : Path) := integrand_integrable hr hb ht z
  have hc (z : Path) := cost_continuous (hi z) ht
  have hh : IsStoppingRule t (firstHit r t κ) := firstHit_isStoppingRule ht hc
  have hzero (z : Path) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
      action r t z 0 s = cost r t z s := by
    rw [action_eq (hi z) ⟨le_rfl, ht⟩ hs]
    simp [cost]
  unfold cutoffValue
  refine sSup_le ?_
  rintro _ ⟨τ, rfl⟩
  let σ : {σ : Path → ℝ // IsStoppingRule t σ} :=
    ⟨fun z => min (τ.val z) (firstHit r t κ z), stoppingRule_min τ.property hh⟩
  have hsmall : sInf (uncutoffCosts r t x σ.val) < (m : EReal) :=
    (le_sSup (mem_range_self σ) : sInf (uncutoffCosts r t x σ.val) ≤
      uncutoffValue r t x).trans_lt hv
  have hex : ∃ v ∈ uncutoffCosts r t x σ.val, v < (m : EReal) := by
    by_contra! hn
    exact hsmall.not_ge (le_sInf hn)
  obtain ⟨_, ⟨z, hz0, hzt, rfl⟩, hz⟩ := hex
  have hcost : cost r t z (σ.val z) < m := by
    rw [hzero z (σ.property.1 z)] at hz
    exact EReal.coe_lt_coe_iff.mp hz
  have hnot : ¬ ((hits r t κ z).Nonempty ∧ firstHit r t κ z ≤ τ.val z) := by
    rintro ⟨hne, hle⟩
    have hmem : firstHit r t κ z ∈ hits r t κ z := by
      rw [firstHit, if_pos hne]
      exact (hits_compact (hc z)).sInf_mem hne
    obtain ⟨hs, a, ha, hhit⟩ := hmem
    have hb' := cost_lower_bound r ht hR hb (hi z) ⟨ha.1, ha.2.trans hs.2⟩
    have heq : σ.val z = firstHit r t κ z := min_eq_right hle
    rw [heq] at hcost
    linarith only [hm, hb', hhit, hcost]
  have hτ : τ.val z ≤ firstHit r t κ z := by
    by_cases hn : (hits r t κ z).Nonempty
    · exact le_of_not_ge (fun hle => hnot ⟨hn, hle⟩)
    · rw [firstHit, if_neg hn]
      exact (τ.property.1 z).2
  have heq : σ.val z = τ.val z := min_eq_left hτ
  have hadm (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (τ.val z)) :
      action r t z a (τ.val z) < κ := by
    have hτt := τ.property.1 z
    by_contra! hk
    rw [action_eq (hi z) ⟨ha.1, ha.2.trans hτt.2⟩ hτt] at hk
    have hmem : τ.val z ∈ hits r t κ z := ⟨hτt, a, ha, hk⟩
    have hne : (hits r t κ z).Nonempty := ⟨_, hmem⟩
    apply hnot
    refine ⟨hne, ?_⟩
    rw [firstHit, if_pos hne]
    exact csInf_le (hits_compact (hc z)).bddBelow hmem
  rw [heq, ← hzero z (τ.property.1 z)] at hcost
  refine le_trans (sInf_le (a := (action r t z 0 (τ.val z) : EReal)) ?_)
    (EReal.coe_le_coe_iff.mpr hcost.le)
  exact ⟨z, hz0, hzt, hadm, rfl⟩

/-- Once the cutoff exceeds the uncutoff value plus tR, its constraint does
not change the value. The bound holds with only measurability and bounded growth. -/
theorem cutoffValue_eq_uncutoffValue (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t x R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (hv : uncutoffValue r t x < ((κ - t * R : ℝ) : EReal)) :
    cutoffValue r κ t x = uncutoffValue r t x := by
  refine le_antisymm ?_ (uncutoffValue_le_cutoffValue r κ t x)
  by_contra! hlt
  obtain ⟨m, hm, hmin⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min hlt hv)
  have hmR := EReal.coe_lt_coe_iff.mp (hmin.trans_le (min_le_right _ _))
  have hcut := cutoffValue_le_of_uncutoff_lt r hr ht hR hb hm (lt_sub_iff_add_lt.mp hmR)
  exact (hmin.trans_le (min_le_left _ _)).not_ge hcut

/-- For `κ > tR`, the entire zero level set is the one without the cutoff. -/
theorem cutoffValue_eq_zero_iff_uncutoffValue_eq_zero (r : Growth)
    (hr : Measurable (Function.uncurry r)) {κ t x R : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hb : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (hκ : t * R < κ) : cutoffValue r κ t x = 0 ↔ uncutoffValue r t x = 0 := by
  have hpos : (0 : EReal) < ((κ - t * R : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_pos.mpr hκ)
  have eq (h : uncutoffValue r t x ≤ 0) :=
    cutoffValue_eq_uncutoffValue r hr ht hR hb (h.trans_lt hpos)
  constructor
  · intro hc
    have hle := uncutoffValue_le_cutoffValue r κ t x
    rw [hc] at hle
    rwa [← eq hle]
  · intro hu
    rw [eq hu.le, hu]

end

end Lip2105

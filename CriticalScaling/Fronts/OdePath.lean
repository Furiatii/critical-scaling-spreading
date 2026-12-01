import CriticalScaling.Model.Kernel

/-! The ODE trajectory gives a zero of the critical profile. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

theorem ode_has_zero_cutoff_value (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t R m M : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (φ : ℝ → ℝ → ℝ) (hφc : Continuous (Function.uncurry φ))
    (hφ : ∀ s ∈ Icc (0 : ℝ) t, ∀ y, m ≤ φ s y ∧ φ s y ≤ M ∧ r s y = (φ s y)^2 / 2)
    (X : ℝ → ℝ) (hX : Continuous X) (hX0 : X 0 = 0)
    (hXint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      X b - X a = ∫ u in a..b, φ u (X u)) :
    cutoffValue r κ t (X t) = 0 := by
  let q : ℝ → ℝ := fun s => φ s (X s)
  have hq : Continuous q := hφc.comp (continuous_id.prodMk hX)
  let vel : ℝ → ℝ := fun s => -q (max (t - s) 0)
  have hv : Continuous vel :=
    (hq.comp ((continuous_const.sub continuous_id).max continuous_const)).neg
  let z : Path :=
    { pos := fun s => X t + ∫ u in (0 : ℝ)..s, vel u
      velocity := vel
      locallySquareIntegrable := fun s _ => by
        refine memLp_of_bounded (a := -M) (b := -m) ?_ hv.aestronglyMeasurable 2
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := s))]
          with u hu
        have hu' : max (t - u) 0 ∈ Icc (0 : ℝ) t :=
          ⟨le_max_right _ _, max_le (sub_le_self _ hu.1) ht⟩
        exact ⟨neg_le_neg (hφ _ hu' (X _)).2.1, neg_le_neg (hφ _ hu' (X _)).1⟩
      primitive := fun s _ => by simp }
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : z.pos s = X (t - s) := by
    change X t + (∫ u in (0 : ℝ)..s, vel u) = X (t - s)
    have heq : (∫ u in (0 : ℝ)..s, vel u) = ∫ u in (0 : ℝ)..s, -q (t - u) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hs.1]
      intro u hu
      simp only [vel, max_eq_left (sub_nonneg.mpr (hu.2.trans hs.2))]
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero]
    have := hXint (t - s) t (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) le_rfl
    dsimp [q]
    linarith only [this]
  have hz0 : z.pos 0 = X t := by rw [hz 0 ⟨le_rfl, ht⟩, sub_zero]
  have hzt : z.pos t = 0 := by rw [hz t ⟨ht, le_rfl⟩, sub_self, hX0]
  have hcost (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : cost r t z s = 0 := by
    unfold cost
    calc
      _ = ∫ u in (0 : ℝ)..s, (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hs.1]
        intro u hu
        have hu' : u ∈ Icc (0 : ℝ) t := ⟨hu.1, hu.2.trans hs.2⟩
        have hrev : t - u ∈ Icc (0 : ℝ) t :=
          ⟨sub_nonneg.mpr hu'.2, sub_le_self _ hu'.1⟩
        simp only [integrand, hz u hu']
        change (vel u)^2 / 2 - r (t - u) (X (t - u)) = 0
        rw [(hφ _ hrev (X _)).2.2]
        simp only [vel, max_eq_left hrev.1, q, neg_sq, sub_self]
      _ = 0 := by simp
  apply le_antisymm
  · exact value_le ht (fun w => integrand_integrable hr hR ht w) z hz0 hzt
      (fun a b ha hab hb => by
        rw [hcost b ⟨ha.trans hab, hb⟩, hcost a ⟨ha, hab.trans hb⟩, sub_zero]
        exact hκ)
      (fun s hs => (hcost s hs).le)
  · let τ : {τ : Path → ℝ // IsStoppingRule t τ} :=
      ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, ht⟩, fun _ _ _ _ _ _ => rfl⟩⟩
    unfold cutoffValue
    refine (le_sInf ?_).trans (le_sSup (mem_range_self τ))
    rintro _ ⟨w, _, _, _, rfl⟩
    simp [τ, action]

end Lip2105

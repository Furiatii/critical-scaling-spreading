import CriticalScaling.Continuous.Concentrate

/-! The deterministic exclusion used in the upper bound is uniform in the endpoint. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- The same window length rules out all paths with infinite-value endpoints.
The positive loss proportional to interval length allows the weak constraints
to be repaired into strict ones, contradicting the infinite value. -/
theorem no_weak_path_at_infinite_profile (r : Growth) (hr : Measurable (Function.uncurry r))
    {κ t R E : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hbound : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 ≤ r s y ∧ r s y ≤ R) :
    ∃ ℓ > 0, ∀ f : Path, f.pos t = 0 → energy f t ≤ E →
      cutoffValue r κ t (f.pos 0) = ⊤ →
      ∀ e s0 : ℝ, 0 ≤ s0 → e < κ / 4 → e < s0 * ℓ →
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
          cost r t f b - cost r t f a ≤ κ + e - s0 * (b - a)) → False := by
  obtain ⟨ℓ, hℓ, repair⟩ := concentration ht hκ hR hE hr hbound
  refine ⟨ℓ, hℓ, fun f hft hfE htop e s0 hs0 heκ heℓ hweak => ?_⟩
  have hcost (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : cost r t f s ≤ κ + e := by
    have hw := hweak 0 s le_rfl hs.1 hs.2
    rw [show cost r t f 0 = 0 by simp [cost], sub_zero, sub_zero] at hw
    exact hw.trans (sub_le_self _ (mul_nonneg hs0 hs.1))
  obtain ⟨u, hu0, hut, huviable, hubound⟩ := repair f hfE e s0 (κ + e)
    hs0 heκ heℓ hweak hcost
  have habs (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |r s y| ≤ R := by
    rw [abs_of_nonneg (hbound s hs y).1]
    exact (hbound s hs y).2
  have hfinite := value_le ht.le (integrand_integrable hr habs ht.le) u hu0 (hut.trans hft)
    huviable hubound
  rw [htop] at hfinite
  exact (not_le_of_gt (EReal.coe_lt_top (κ + e))) hfinite

end Lip2105

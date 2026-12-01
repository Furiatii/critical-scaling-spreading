import CriticalScaling.Fronts.SmallKappa
import CriticalScaling.Fronts.OdePath

/-! Both deterministic fronts approach the ODE position as the cutoff decreases. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- For every positive error tolerance, all sufficiently small positive
cutoffs put the zero-profile and finite-profile edges in the given window
above the ODE position. -/
theorem cutoff_fronts_close_to_ode (r : Growth) (hr : Measurable (Function.uncurry r))
    {t R m M L a : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (hL : 0 ≤ L) (ha : 0 < a)
    (hR : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R)
    (φ : ℝ → ℝ → ℝ) (hφc : Continuous (Function.uncurry φ))
    (hφ : ∀ s ∈ Icc (0 : ℝ) t, ∀ y, m ≤ φ s y ∧ φ s y ≤ M ∧ r s y = (φ s y)^2 / 2)
    (hlip : ∀ s ∈ Icc (0 : ℝ) t, ∀ u ∈ Icc (0 : ℝ) t, ∀ y w : ℝ,
      |φ s y - φ u w| ≤ L * (|s - u| + |y - w|))
    (X : ℝ → ℝ) (hX : Continuous X) (hX0 : X 0 = 0)
    (hXint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      X b - X a = ∫ u in a..b, φ u (X u)) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ < κ₀ →
      let Z := sSup {x : ℝ | cutoffValue r κ t x = 0}
      let edge := sSup {x : ℝ | cutoffValue r κ t x ≠ ⊤}
      X t ≤ Z ∧ Z ≤ edge ∧ edge < X t + a := by
  have hM : 0 < M := (hm.trans_le (hφ 0 ⟨le_rfl, ht⟩ 0).1).trans_le
    (hφ 0 ⟨le_rfl, ht⟩ 0).2.1
  let E := Real.exp (L * t)
  let A := 2 * L * (1 + M) * t * t * E
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A / (a / 3)) (show (1 : ℝ) < 2 by norm_num)
  have hpow : 0 < (2 : ℝ)^n := by positivity
  have hthird : 0 < a / 3 := by positivity
  have hA : A / (2 : ℝ)^n < a / 3 := by
    apply (div_lt_iff₀ hpow).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hthird).mp hn
  let D := (2 * L * t / M + (2 : ℝ)^n / m) * E
  have hD : 0 ≤ D := by dsimp [D, E]; positivity
  have hD1 : 0 < D + 1 := by positivity
  refine ⟨(a / 3) / (D + 1), div_pos hthird hD1, ?_⟩
  intro κ hκ hk
  dsimp only
  have hkD : κ * D < a / 3 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ.le).trans_lt
      ((lt_div_iff₀ hD1).mp hk)
  have herr : (2 * L * ((1 + M) * (t / (2 : ℝ)^n) + κ / M) * t
      + (2 : ℝ)^n * (κ / m)) * E = A / (2 : ℝ)^n + κ * D := by
    dsimp [A, D]
    simp only [div_eq_mul_inv]
    ring
  let F : Set ℝ := {x | cutoffValue r κ t x ≠ ⊤}
  let G : Set ℝ := {x | cutoffValue r κ t x = 0}
  have hbound (x : ℝ) (hx : x ∈ F) : x ≤ X t + 2 * (a / 3) := by
    have hx' := finite_profile_le_ode_add_error r hr hκ.le ht hm hL hR φ hφc hφ hlip X hX
      hX0 hXint hx n
    change x ≤ X t + _ * E at hx'
    rw [herr] at hx'
    linarith only [hx', hkD, hA]
  have hsub : G ⊆ F := fun x hx => by
    change cutoffValue r κ t x = 0 at hx
    change cutoffValue r κ t x ≠ ⊤
    simp [hx]
  have hXG : X t ∈ G := ode_has_zero_cutoff_value r hr hκ ht hR φ hφc hφ X hX hX0 hXint
  have hFB : BddAbove F := ⟨_, hbound⟩
  have hGB : BddAbove G := hFB.mono hsub
  have hG : G.Nonempty := ⟨_, hXG⟩
  have hF : F.Nonempty := hG.mono hsub
  change X t ≤ sSup G ∧ sSup G ≤ sSup F ∧ sSup F < X t + a
  refine ⟨le_csSup hGB hXG, csSup_le hG (fun _ hx => le_csSup hFB (hsub hx)), ?_⟩
  exact (csSup_le hF hbound).trans_lt (by linarith only [ha])

end Lip2105

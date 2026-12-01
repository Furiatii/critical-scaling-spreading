import CriticalScaling.Interfaces.InterfaceEnvelopes
import CriticalScaling.Interfaces.InterfaceDirections

/-! A finite family of spatially separated interfaces admits a bounded
Lipschitz displacement field with a prescribed direction near each curve. -/

namespace Lip2105

open Set
open scoped NNReal BigOperators

theorem exists_separated_interface_field {ι : Type*} [Fintype ι]
    {γ σ : ι → ℝ → ℝ} {Lg Ls : ℝ≥0} {ρ : ℝ} {I : Set ℝ}
    (hρ : 0 < ρ)
    (hg : ∀ j, LipschitzWith Lg (γ j))
    (hs : ∀ j, LipschitzWith Ls (σ j))
    (hsb : ∀ j s, |σ j s| ≤ 1)
    (sep : ∀ s ∈ I, ∀ i j : ι, i ≠ j → ρ ≤ |γ i s - γ j s|) :
    ∃ (A : ℝ → ℝ → ℝ) (L : ℝ≥0),
      LipschitzWith L (Function.uncurry A) ∧
      (∀ s y, |A s y| ≤ (Fintype.card ι : ℝ)) ∧
      (∀ s ∈ I, ∀ y, |A s y| ≤ 1) ∧
      ∀ s ∈ I, ∀ y j, |y - γ j s| ≤ ρ / 4 → A s y = σ j s := by
  classical
  let C := Real.toNNReal (4 / ρ)
  let u (d : ℝ) := 2 - (C : ℝ) * |d|
  let χ (d : ℝ) := max 0 (min 1 (u d))
  have c0 : (C : ℝ) = 4 / ρ := Real.coe_toNNReal _ (by positivity)
  have hU : LipschitzWith C u := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    change |2 - (C : ℝ) * |a| - (2 - (C : ℝ) * |b|)| ≤ (C : ℝ) * |a - b|
    rw [show 2 - (C : ℝ) * |a| - (2 - (C : ℝ) * |b|) =
      (C : ℝ) * (|b| - |a|) by ring, abs_mul, abs_of_nonneg C.coe_nonneg, ← abs_sub_comm |a| |b|]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) C.coe_nonneg
  have hχ : LipschitzWith C χ := (hU.const_min 1).const_max 0
  have hχB (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχZero {x : ℝ} (h : ρ / 2 ≤ |x|) : χ x = 0 := by
    have hh : 2 ≤ (C : ℝ) * |x| := by
      rw [c0, div_mul_eq_mul_div, le_div_iff₀ hρ]
      linarith only [h]
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hh))
  have hχOne {x : ℝ} (h : |x| ≤ ρ / 4) : χ x = 1 := by
    have hh : (C : ℝ) * |x| ≤ 1 := by
      rw [c0, div_mul_eq_mul_div, div_le_iff₀ hρ]
      linarith only [h]
    have hle : 1 ≤ u x := by dsimp [u]; linarith only [hh]
    simp [χ, min_eq_left hle]
  let T (j : ι) (p : ℝ × ℝ) : ℝ := σ j p.1 * χ (p.2 - γ j p.1)
  let A (s y : ℝ) : ℝ := ∑ j, T j (s, y)
  let W := Ls + C * (1 + Lg)
  have fd (j : ι) : LipschitzWith (1 + Lg) (fun p : ℝ × ℝ => p.2 - γ j p.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_add, NNReal.coe_one]
    have h1 : |x.2 - y.2| ≤ dist x y := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have h2 := (hg j).dist_le_mul x.1 y.1
    rw [Real.dist_eq] at h2
    have h3 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [show x.2 - γ j x.1 - (y.2 - γ j y.1) = (x.2 - y.2) - (γ j x.1 - γ j y.1) by ring]
    have h4 := (abs_sub _ _).trans (add_le_add h1 (h2.trans
      (mul_le_mul_of_nonneg_left h3 Lg.coe_nonneg)))
    linarith only [h4]
  have fb (j : ι) (p : ℝ × ℝ) : |T j p| ≤ 1 := by
    change |σ j p.1 * χ (p.2 - γ j p.1)| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχB _).1]
    simpa only [mul_one] using mul_le_mul (hsb j p.1) (hχB _).2 (hχB _).1 zero_le_one
  have fLip (j : ι) : LipschitzWith W (T j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h' := (hs j).dist_le_mul x.1 y.1
    have hp : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hσσ := h'.trans (mul_le_mul_of_nonneg_left hp Ls.coe_nonneg)
    have hχχ := (hχ.comp (fd j)).dist_le_mul x y
    let v (p : ℝ × ℝ) := χ (p.2 - γ j p.1)
    change |σ j x.1 - σ j y.1| ≤ (Ls : ℝ) * dist x y at hσσ
    change dist (v x) (v y) ≤ ((C * (1 + Lg)) : ℝ≥0) * dist x y at hχχ
    rw [Real.dist_eq] at hχχ ⊢
    change |σ j x.1 * v x - σ j y.1 * v y| ≤ (W : ℝ) * dist x y
    have he : σ j x.1 * v x - σ j y.1 * v y =
        (σ j x.1 - σ j y.1) * v y + σ j x.1 * (v x - v y) := by ring
    rw [he]
    have h1 : |σ j x.1 - σ j y.1| * |v y| ≤ (Ls : ℝ) * dist x y :=
      (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (hχB _).1]; exact (hχB _).2)).trans hσσ
    have h2 : |σ j x.1| * |v x - v y| ≤ ((C * (1 + Lg)) : ℝ≥0) * dist x y :=
      (mul_le_of_le_one_left (abs_nonneg _) (hsb j x.1)).trans hχχ
    have h := abs_add_le ((σ j x.1 - σ j y.1) * v y) (σ j x.1 * (v x - v y))
    rw [abs_mul, abs_mul] at h
    simpa only [W, NNReal.coe_add, add_mul] using h.trans (add_le_add h1 h2)
  have hlA : LipschitzWith ((Fintype.card ι : ℝ≥0) * W) (Function.uncurry A) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (∑ j, T j x) (∑ j, T j y) ≤ _
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |T j x - T j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (W : ℝ) * dist x y := by
        exact Finset.sum_le_sum fun j _ => by simpa only [Real.dist_eq] using (fLip j).dist_le_mul x y
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have onlyOne {s y : ℝ} (hh : s ∈ I) {i : ι} (hi : |y - γ i s| < ρ / 2) :
      ∀ j, j ≠ i → T j (s, y) = 0 := by
    intro j hji
    have far : ρ / 2 ≤ |y - γ j s| := by
      by_contra! h
      have tri := abs_sub_le (γ i s) (y : ℝ) (γ j s)
      rw [abs_sub_comm (γ i s) y] at tri
      linarith only [tri, hi, h, sep s hh i j (Ne.symm hji)]
    simp [T, hχZero far]
  have reduce {s y : ℝ} (hh : s ∈ I) (i : ι) (hi : |y - γ i s| < ρ / 2) :
      A s y = T i (s, y) := by
    unfold A
    exact Finset.sum_eq_single i (fun j _ hne => onlyOne hh hi j hne)
      (fun h => False.elim (h (Finset.mem_univ i)))
  refine ⟨A, _, hlA, ?_, ?_, ?_⟩
  · intro s y
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => fb j (s, y) :
        ∑ j, |T j (s, y)| ≤ ∑ _ : ι, (1 : ℝ)))
  · intro s hh y
    by_cases h : ∃ i, |y - γ i s| < ρ / 2
    · obtain ⟨i, hi⟩ := h
      rw [reduce hh i hi]
      exact fb i _
    · have hn : ∀ i, T i (s, y) = 0 := by
        intro i
        exact mul_eq_zero_of_right _ (hχZero (le_of_not_gt (fun hi => h ⟨i, hi⟩)))
      simp [A, hn]
  · intro s hh y j hy
    have h : |y - γ j s| < ρ / 2 := by linarith only [hy, hρ]
    simp [reduce hh j h, T, hχOne hy]

end Lip2105

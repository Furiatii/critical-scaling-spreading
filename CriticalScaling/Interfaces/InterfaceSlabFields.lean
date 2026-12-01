import CriticalScaling.Interfaces.InterfaceChart
import CriticalScaling.Interfaces.InterfaceCriterion

/-! A single Lipschitz displacement field assembled from fields on disjoint
time slabs. Its temporal ramps can be chosen before the spatial displacement. -/

namespace Lip2105

open Set OMA.S_arxiv_2105_06985
open scoped NNReal BigOperators

private lemma bounded_lipschitz_mul {f g : ℝ × ℝ → ℝ} {K L M N : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (bf : ∀ x, |f x| ≤ (M : ℝ)) (bg : ∀ x, |g x| ≤ (N : ℝ)) :
    LipschitzWith (N * K + M * L) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [show f x * g x - f y * g y = (f x - f y) * g y + f x * (g x - g y) by ring]
  have h := abs_add_le ((f x - f y) * g y) (f x * (g x - g y))
  rw [abs_mul, abs_mul] at h
  refine h.trans ?_
  have h3 := mul_le_mul h1 (bg y) (abs_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg)
  have h4 := mul_le_mul (bf x) h2 (abs_nonneg _) M.coe_nonneg
  simp only [NNReal.coe_add, NNReal.coe_mul]
  linarith only [h3,h4]

private lemma time_gate_support {a b c s : ℝ} (hc : 0 < c) (h : s ∉ Ioo a b) :
    ramp (b - a) c (s - a) = 0 := by
  unfold ramp
  apply max_eq_left
  by_cases hl : s ≤ a
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hc.le))
  · have hr : b ≤ s := le_of_not_gt fun h' => h ⟨lt_of_not_ge hl, h'⟩
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) hc.le))

/-- Choose a bounded global Lipschitz field agreeing exactly with the
prescribed slab field at times that stay a distance c from the ends. -/
theorem patch_slab_fields {J : Type*} [Fintype J]
    (a b : J → ℝ) (disj : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (F : J → Growth) (L M : J → ℝ≥0) (hl : ∀ i, LipschitzWith (L i) (Function.uncurry (F i)))
    (hF : ∀ i s y, |F i s y| ≤ (M i : ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ (A : Growth) (W : ℝ≥0), LipschitzWith W (Function.uncurry A) ∧
      (∀ s y, |A s y| ≤ ∑ i, (M i : ℝ)) ∧
      ∀ i s y, a i + c ≤ s → s ≤ b i - c → A s y = F i s y := by
  classical
  let gate (i : J) (s : ℝ) := ramp (b i - a i) c (s - a i)
  let Z (i : J) (p : ℝ × ℝ) := gate i p.1 * F i p.1 p.2
  let A (s y : ℝ) := ∑ i, Z i (s,y)
  let Lg := Real.toNNReal (1 / c)
  have lag (i : J) : LipschitzWith 1 (fun p : ℝ × ℝ => p.1 - a i) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_sub_right]
    exact le_max_left _ _
  have gateLip (i : J) : LipschitzWith Lg (fun p : ℝ × ℝ => gate i p.1) := by
    simpa only [mul_one, Lg, gate, Function.comp_def] using (ramp_lip (t := b i - a i) hc).comp (lag i)
  have gateB (i : J) (s : ℝ) : |gate i s| ≤ 1 := by
    rw [abs_of_nonneg (ramp_nonneg _ _ _)]
    exact ramp_le_one _ _ _
  let K (i : J) := M i * Lg + L i
  have Zlip (i : J) : LipschitzWith (K i) (Z i) := by
    simpa only [K, Z, Function.uncurry, one_mul] using bounded_lipschitz_mul (M := 1) (N := M i)
      (gateLip i) (hl i) (fun p => gateB i p.1) (fun p => hF i p.1 p.2)
  let W : ℝ≥0 := ∑ i, K i
  have Alip : LipschitzWith W (Function.uncurry A) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (∑ i, Z i p) (∑ i, Z i q) ≤ _
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, (K i : ℝ) * dist p q := Finset.sum_le_sum fun i _ => by
        simpa only [Real.dist_eq] using (Zlip i).dist_le_mul p q
      _ = _ := by simp only [W, NNReal.coe_sum, Finset.sum_mul]
  refine ⟨A, W, Alip, ?_, ?_⟩
  · intro s y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    change |gate i s * F i s y| ≤ (M i : ℝ)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gateB i s)).trans (hF i s y)
  · intro i s y hleft hright
    have hsi : s ∈ Ioo (a i) (b i) := ⟨by linarith only [hleft,hc], by linarith only [hright,hc]⟩
    have hg1 : gate i s = 1 := ramp_one hc
      (by linarith only [hleft]) (by linarith only [hright])
    have hg0 (j : J) (hne : j ≠ i) : Z j (s,y) = 0 := by
      have hsj : s ∉ Ioo (a j) (b j) :=
        fun h => (Set.disjoint_left.mp (disj (Ne.symm hne))) hsi h
      simp [Z, gate, time_gate_support hc hsj]
    unfold A
    rw [Finset.sum_eq_single i (fun j _ hne => hg0 j hne)
      (fun h => False.elim (h (Finset.mem_univ i)))]
    simp [Z, hg1]

end Lip2105

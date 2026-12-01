import CriticalScaling.Band.Occupation

/-! Upper first-moment bounds inside an observation tube, with separate
factors for deterministic exceptional times and visits to a thin strip. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private lemma conv_at_start (d h : ℝ) (l j : ℤ) (n : ℕ) :
    (∑' i : ℤ, conv d h n (i - l) * mass d h (j - i)) = conv d h (n + 1) (j - l) := by
  change (∑' i : ℤ, conv d h n (i - l) * mass d h (j - i)) =
    ∑' i : ℤ, conv d h n i * mass d h (j - l - i)
  rw [← tsum_shift (fun i => conv d h n i * mass d h (j - l - i)) l]
  exact tsum_congr fun i => by rw [show j - l - (i - l) = j - i by ring]

private lemma lin_uniform_at_start {d h : ℝ} (m : ℕ → ℤ → ℝ≥0∞) (B : ℝ≥0∞)
    (l : ℤ) (N : ℕ) (always : ∀ n < N, ∀ i : ℤ, m n i ≤ B) :
    ∀ n ≤ N, ∀ j, lin d h m (delta l) n j ≤ B ^ n * conv d h n (j - l) := by
  intro n
  induction n with
  | zero => intro _ j; simp [lin, delta, conv, sub_eq_zero]
  | succ n ih =>
    intro hn j
    rw [lin, ← conv_at_start d h l j n, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    refine (mul_le_mul_left (mul_le_mul' (ih (Nat.le_of_succ_le hn) i)
      (always n (Nat.lt_of_succ_le hn) i)) _).trans_eq ?_
    rw [pow_succ]
    ring

private lemma lin_const_one_at_start (d h : ℝ) (l : ℤ) (N : ℕ) (j : ℤ) :
    lin d h (fun _ _ => 1) (delta l) N j = conv d h N (j - l) := by
  induction N generalizing j with
  | zero => simp [lin, delta, conv, sub_eq_zero]
  | succ n ih =>
    simp only [lin, ih, mul_one]
    exact conv_at_start d h l j n

/-- Dominate by a different kernel inside a tube. The error is bounded by the
global rate cap and the mass of paths that leave the tube. -/
theorem lin_tube_domination {d h : ℝ} (m u : ℕ → ℤ → ℝ≥0∞) (l : ℤ) (a : ℝ)
    (B : ℝ≥0∞) (N : ℕ)
    (inside : ∀ n < N, ∀ i : ℤ, ¬ a ≤ |h * ((i - l : ℤ) : ℝ)| → m n i ≤ u n i)
    (always : ∀ n < N, ∀ i : ℤ, m n i ≤ B) :
    ∃ H : ℤ → ℝ≥0∞,
      (∀ j, lin d h m (delta l) N j ≤ lin d h u (delta l) N j + H j) ∧
      (∑' j, H j) ≤ B ^ N * ∑ s ∈ Finset.range N, tail d h s a := by
  have uniform := lin_uniform_at_start m B l N always (d := d) (h := h)
  have aux : ∀ n ≤ N, ∃ H : ℤ → ℝ≥0∞,
      (∀ j, lin d h m (delta l) n j ≤ lin d h u (delta l) n j + H j) ∧
      (∑' j, H j) ≤ B ^ n * ∑ s ∈ Finset.range n, tail d h s a := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => 0, fun _ => by simp [lin], by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨H, hH, totalH⟩ := ih (Nat.le_of_succ_le hn)
      have nN : n < N := Nat.lt_of_succ_le hn
      let O (i : ℤ) := if a ≤ |h * ((i - l : ℤ) : ℝ)| then conv d h n (i - l) else 0
      let F (i : ℤ) := H i * B + B ^ (n + 1) * O i
      refine ⟨fun j => ∑' i, F i * mass d h (j - i), ?_, ?_⟩
      · intro j
        have point (i : ℤ) : lin d h m (delta l) n i * m n i ≤
            lin d h u (delta l) n i * u n i + F i := by
          by_cases hi : a ≤ |h * ((i - l : ℤ) : ℝ)|
          · have b := mul_le_mul' (uniform n nN.le i) (always n nN i)
            have hum : B ^ n * conv d h n (i - l) * B = B ^ (n + 1) * O i := by
              rw [pow_succ]
              simp only [O, if_pos hi]
              ring
            exact (b.trans_eq hum).trans
              ((le_add_self : B ^ (n + 1) * O i ≤ F i).trans le_add_self)
          · refine (mul_le_mul_left (hH i) _).trans ?_
            rw [add_mul]
            exact add_le_add
              (mul_le_mul_right (inside n nN i hi) _)
              ((mul_le_mul_right (always n nN i) _).trans le_self_add)
        simp only [lin]
        refine (ENNReal.tsum_le_tsum fun i => mul_le_mul_left (point i) _).trans ?_
        simp only [add_mul, ENNReal.tsum_add]
        exact le_rfl
      · rw [ENNReal.tsum_comm]
        have fold (i : ℤ) : (∑' j, F i * mass d h (j - i)) = F i := by
          rw [ENNReal.tsum_mul_left, tsum_shift (mass d h) i, tsum_mass, mul_one]
        simp_rw [fold]
        have sumO : (∑' i, O i) = tail d h n a := by
          unfold tail
          exact tsum_shift (fun z : ℤ => if a ≤ |h * (z : ℝ)| then conv d h n z else 0) l
        simp only [F, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          sumO, Finset.sum_range_succ, mul_add]
        apply add_le_add_left
        calc
          _ ≤ B ^ n * (∑ s ∈ Finset.range n, tail d h s a) * B := mul_le_mul_left totalH _
          _ = _ := by rw [pow_succ]; ring
  exact aux N le_rfl

private lemma lin_time_scale (d h : ℝ) (m : ℕ → ℤ → ℝ≥0∞) (f : ℤ → ℝ≥0∞)
    (b : ℕ → ℝ≥0∞) (n : ℕ) (j : ℤ) :
    lin d h (fun k i => b k * m k i) f n j =
      (∏ k ∈ Finset.range n, b k) * lin d h m f n j := by
  induction n generalizing j with
  | zero => simp [lin]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    change (∑' i : ℤ, lin d h (fun k i => b k * m k i) f n i * (b n * m n i) *
      mass d h (j - i)) = _ * (∑' i : ℤ, lin d h m f n i * m n i * mass d h (j - i))
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by rw [ih]; ring

/-- Upper first-moment kernel with exceptional generations and a thin strip.
The baseline factor b charges deterministic errors at prescribed times.
Inside the tube, u accounts for extra growth in the thin strip. -/
theorem cantor_weighted_block_kernel {d h a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h)
    (hhd : h ≤ d) (ha : 0 ≤ a) {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (m : ℕ → ℤ → ℝ≥0∞) (u : ℤ → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (hu : ∀ i, u i ^ q = 1 + if i ∈ centeredBandSites d h a then v else 0)
    (k n : ℕ) (hn : n ≤ k * N) (l : ℤ) {w : ℝ} (B : ℝ≥0∞)
    (inside : ∀ s < n + 1, ∀ i : ℤ, ¬ w ≤ |h * ((i - l : ℤ) : ℝ)| → m s i ≤ b s * u i)
    (always : ∀ s < n + 1, ∀ i : ℤ, m s i ≤ B) :
    ∃ H : ℤ → ℝ≥0∞,
      (∀ j, lin d h m (delta l) (n + 1) j ≤
          (∏ s ∈ Finset.range (n + 1), b s) * conv d h (n + 1) (j - l) ^ (1 / p) *
            ((1 + v) * 2 ^ k) ^ (1 / q) + H j) ∧
      (∑' j, H j) ≤ B ^ (n + 1) * ∑ s ∈ Finset.range (n + 1), tail d h s w := by
  obtain ⟨H, hH, total⟩ := lin_tube_domination m (fun s i => b s * u i) l w B (n + 1) inside always
  refine ⟨H, fun j => (hH j).trans ?_, total⟩
  have holder := lin_centeredBand_holder hd hd1 hh hhd ha horizon v hv hpq (fun _ _ => 1) u hu
    k n hn l j
  simp only [one_mul, ENNReal.one_rpow, lin_const_one_at_start] at holder
  rw [lin_time_scale]
  apply add_le_add_left
  rw [mul_assoc]
  exact mul_le_mul_right holder _


/-- The same kernel bound summed over the candidate destination cell.
Hölder is applied to the sum itself to avoid a factor for its cardinality. -/
theorem cantor_weighted_block_cell {d h a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h)
    (hhd : h ≤ d) (ha : 0 ≤ a) {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (m : ℕ → ℤ → ℝ≥0∞) (u : ℤ → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (hu : ∀ i, u i ^ q = 1 + if i ∈ centeredBandSites d h a then v else 0)
    (k n : ℕ) (hn : n ≤ k * N) (l : ℤ) {w : ℝ} (B : ℝ≥0∞) (J : Finset ℤ)
    (inside : ∀ s < n + 1, ∀ i : ℤ, ¬ w ≤ |h * ((i - l : ℤ) : ℝ)| → m s i ≤ b s * u i)
    (always : ∀ s < n + 1, ∀ i : ℤ, m s i ≤ B) :
    (∑ j ∈ J, lin d h m (delta l) (n + 1) j) ≤
      (∏ s ∈ Finset.range (n + 1), b s) *
        (∑ j ∈ J, conv d h (n + 1) (j - l)) ^ (1 / p) *
        ((1 + v) * 2 ^ k) ^ (1 / q) +
      B ^ (n + 1) * ∑ s ∈ Finset.range (n + 1), tail d h s w := by
  obtain ⟨H, hH, total⟩ := lin_tube_domination m (fun s i => b s * u i) l w B (n + 1) inside always
  refine (Finset.sum_le_sum fun j _ => hH j).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ((ENNReal.sum_le_tsum _).trans total)
  simp_rw [lin_time_scale d h (fun _ i => u i) (delta l) b (n + 1), ← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_right
  let Φ (j : ℤ) := conv d h (n + 1) (j - l)
  let Ψ (j : ℤ) := lin d h
    (fun _ i => 1 + if i ∈ centeredBandSites d h a then v else 0) (delta l) (n + 1) j
  have term (j : ℤ) : lin d h (fun _ i => u i) (delta l) (n + 1) j ≤
      Φ j ^ (1 / p) * Ψ j ^ (1 / q) := by
    have dm : (fun i => delta l i * delta l i) = delta l := by
      funext i
      by_cases hix : i = l <;> simp [delta, hix]
    have dp (s : ℝ) (hs : 0 < s) : (fun i => delta l i ^ s) = delta l := by
      funext i
      by_cases hix : i = l <;> simp [delta, hix, ENNReal.zero_rpow_of_pos hs]
    have uq : (fun (_ : ℕ) i => u i ^ q) =
        fun _ i => 1 + if i ∈ centeredBandSites d h a then v else 0 := by
      funext _ i
      exact hu i
    have result := lin_mul_le_holder d h hpq (fun _ _ => 1) (fun _ i => u i)
      (delta l) (delta l) (n + 1) j
    rw [dm, dp p hpq.pos, dp q hpq.symm.pos, uq] at result
    simpa only [one_mul, ENNReal.one_rpow, lin_const_one_at_start, Φ, Ψ] using result
  have hsum := ENNReal.inner_le_Lp_mul_Lq (s := J)
    (fun j => Φ j ^ (1 / p)) (fun j => Ψ j ^ (1 / q)) hpq
  simp only [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne',
    one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one] at hsum
  refine (Finset.sum_le_sum fun j _ => term j).trans (hsum.trans ?_)
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hpq.symm.pos.le)
  exact (ENNReal.sum_le_tsum _).trans (lin_centeredBand_total_le hd hd1 hh hhd ha horizon v hv k n hn l)

end
end Lip2105

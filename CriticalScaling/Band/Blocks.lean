import CriticalScaling.Band.Truncation
import CriticalScaling.Band.Kernel

/-! Time charges and rate factors for the upper bound on a single block. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

def smallPositiveWidths (f : ℝ → ℝ) (σ : ℝ) : Set ℝ :=
  {s | 0 < f s ∧ f s < 3 * σ}

def cantorCharge (f : ℝ → ℝ) (σ a s u : ℝ) : ℝ :=
  (volume (smallPositiveWidths f σ ∩ Icc s u)).toReal / a

theorem cantor_charge_nonneg {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) (σ s u : ℝ) :
    0 ≤ cantorCharge f σ a s u :=
  div_nonneg ENNReal.toReal_nonneg ha

theorem cantor_charge_sum {a τ t σ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (f : ℝ → ℝ) (hf : Continuous f) (P : ℕ) (hP : (P : ℝ) * τ = t) :
    (∑ j ∈ Finset.range P, cantorCharge f σ a (j * τ) ((j + 1) * τ)) ≤
      cantorCharge f σ a 0 t := by
  let S := smallPositiveWidths f σ
  let J (k : ℕ) := S ∩ Ioc (k * τ) ((k + 1) * τ)
  have hm : MeasurableSet S := (measurableSet_lt measurable_const hf.measurable).inter
    (measurableSet_lt hf.measurable measurable_const)
  have pair {j k : ℕ} (hjk : j < k) : Disjoint (J j) (J k) := by
    refine Set.disjoint_left.mpr fun s hs ht => ?_
    have hk : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
    exact not_lt_of_ge (hs.2.2.trans (mul_le_mul_of_nonneg_right hk hτ.le)) ht.2.1
  have disj : (↑(Finset.range P) : Set ℕ).PairwiseDisjoint J := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact pair h
    · exact (pair h).symm
  have cover : (⋃ j ∈ Finset.range P, J j) ⊆ S ∩ Icc 0 t := by
    intro s hs
    simp only [mem_iUnion] at hs
    obtain ⟨j, hj, h⟩ := hs
    have hj' : (j : ℝ) + 1 ≤ P := by
      exact_mod_cast (show j + 1 ≤ P from Finset.mem_range.mp hj)
    refine ⟨h.1, (show 0 ≤ (j : ℝ) * τ by positivity).trans h.2.1.le, ?_⟩
    rw [← hP]
    exact h.2.2.trans (mul_le_mul_of_nonneg_right hj' hτ.le)
  have sum_le : (∑ j ∈ Finset.range P, volume (J j)) ≤ volume (S ∩ Icc 0 t) := by
    rw [← measure_biUnion_finset disj (fun j _ => hm.inter measurableSet_Ioc)]
    exact measure_mono cover
  have finite : volume (S ∩ Icc 0 t) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (show volume (Icc (0 : ℝ) t) < ⊤ from measure_Icc_lt_top)).ne
  have fin_j (j : ℕ) : volume (J j) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (show volume (Ioc ((j : ℝ) * τ) ((j + 1) * τ)) < ⊤
      from measure_Ioc_lt_top)).ne
  have eq (j : ℕ) : volume (S ∩ Icc (j * τ) ((j + 1) * τ)) = volume (J j) :=
    measure_congr ((ae_eq_refl S).inter Ioc_ae_eq_Icc.symm)
  simp only [cantorCharge, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ ha.le
  change (∑ j ∈ Finset.range P, (volume (S ∩ Icc (j * τ) ((j + 1) * τ))).toReal) ≤ _
  simp only [eq, ← ENNReal.toReal_sum (fun j _ => fin_j j)]
  exact ENNReal.toReal_mono finite sum_le

private lemma window_charge_extend_left (S : Set ℝ) {s u b : ℝ} (hb : 0 ≤ b) :
    (volume (S ∩ Icc (s - b) u)).toReal ≤ (volume (S ∩ Icc s u)).toReal + b := by
  have incl : S ∩ Icc (s - b) u ⊆ (S ∩ Icc s u) ∪ Ico (s - b) s := by
    intro x hx
    by_cases h : s ≤ x
    · exact Or.inl ⟨hx.1, h, hx.2.2⟩
    · exact Or.inr ⟨hx.2.1, lt_of_not_ge h⟩
  have fin : volume (S ∩ Icc s u) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (show volume (Icc s u) < ⊤ from measure_Icc_lt_top)).ne
  have cmp := (measure_mono (μ := volume) incl).trans (measure_union_le _ _)
  rw [Real.volume_Ico, sub_sub_cancel, ← ENNReal.ofReal_toReal fin,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hb] at cmp
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top cmp
  simpa only [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hb)] using this

def exceptionalGeneration (f : ℝ → ℝ) (σ a b : ℝ) (k : ℕ) : Prop :=
  a * b < f ((k : ℝ) * b) ∧ f (k * b) < 2 * σ

open Classical in
theorem block_exception_count {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {ε d a σ A B : ℝ} (hε : 0 < ε) (hd : 0 < d) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : a * (ε * d) ≤ σ) (k0 n : ℕ)
    (window : ∀ k < n, ((k0 + k : ℕ) : ℝ) * (ε * d) ∈ Icc (A - ε * d) B) :
    ((Finset.range n).filter (fun k => exceptionalGeneration f σ a (ε * d) (k0 + k))).card * d ≤
      cantorCharge f σ a A B / ε + d * (1 + 1 / a) := by
  let F := (Finset.range n).filter (fun k => exceptionalGeneration f σ a (ε * d) (k0 + k))
  let addStart : ℕ ↪ ℕ := ⟨(k0 + ·), fun _ _ h => Nat.add_left_cancel h⟩
  let G := F.map addStart
  have card : G.card = F.card := Finset.card_map _
  have hwin (k : ℕ) (hk : k ∈ G) : (k : ℝ) * (ε * d) ∈ Icc (A - ε * d) B := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact window j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hit (k : ℕ) (hk : k ∈ G) : a * (ε * d) < f (k * (ε * d)) ∧
      f (k * (ε * d)) < 2 * σ := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact (Finset.mem_filter.mp hj).2
  have count := sampled_band_times_count hf (mul_pos hε hd) ha ha1 hsmall G hwin hit
  rw [card] at count
  have ext := window_charge_extend_left (smallPositiveWidths f σ) (s := A) (u := B) (mul_pos hε hd).le
  have ext' := div_le_div_of_nonneg_right ext ha.le
  change (F.card : ℝ) * (ε * d) ≤
    (volume (smallPositiveWidths f σ ∩ Icc (A - ε * d) B)).toReal / a + ε * d at count
  have aux : (F.card : ℝ) * (ε * d) ≤
      (volume (smallPositiveWidths f σ ∩ Icc A B)).toReal / a + ε * d * (1 + 1 / a) := by
    rw [add_div] at ext'
    linarith only [count, ext', show ε * d * (1 + 1 / a) = ε * d + ε * d / a by ring]
  change (F.card : ℝ) * d ≤ _
  have scaled := (div_le_div_iff_of_pos_right hε).mpr aux
  have e₁ : (F.card : ℝ) * (ε * d) / ε = F.card * d := by field_simp
  have e₂ : ((volume (smallPositiveWidths f σ ∩ Icc A B)).toReal / a +
      ε * d * (1 + 1 / a)) / ε = cantorCharge f σ a A B / ε + d * (1 + 1 / a) := by
    unfold cantorCharge
    field_simp
  rw [e₁, e₂] at scaled
  exact scaled


/-- The actual generation interval in a block differs from its macroscopic
window by less than one step at each end. -/
theorem cantor_mesh_block_times {ε d τ : ℝ} (ε0 : 0 < ε) (d0 : 0 < d) (τ0 : 0 < τ)
    (small : ε * d ≤ τ) (j : ℕ) :
    let k0 : ℕ := ⌊(j : ℝ) * τ / (ε * d)⌋₊
    let k1 : ℕ := ⌊((j + 1 : ℕ) : ℝ) * τ / (ε * d)⌋₊
    let n := k1 - k0
    1 ≤ n ∧ (n : ℝ) ≤ τ / (ε * d) + 1 ∧
      ∀ k < n, ((k0 + k : ℕ) : ℝ) * (ε * d) ∈ Icc (j * τ - ε * d) ((j + 1) * τ) := by
  dsimp only
  set k0 := ⌊(j : ℝ) * τ / (ε * d)⌋₊
  set k1 := ⌊((j + 1 : ℕ) : ℝ) * τ / (ε * d)⌋₊
  have εd := mul_pos ε0 d0
  have k0le : (k0 : ℝ) ≤ j * τ / (ε * d) := Nat.floor_le (by positivity)
  have k0gt : j * τ / (ε * d) < k0 + 1 := Nat.lt_floor_add_one _
  have k1le : (k1 : ℝ) ≤ ((j : ℝ) + 1) * τ / (ε * d) := by
    simpa only [k1, Nat.cast_add, Nat.cast_one] using Nat.floor_le
      (show 0 ≤ ((j + 1 : ℕ) : ℝ) * τ / (ε * d) by positivity)
  have k1gt : ((j : ℝ) + 1) * τ / (ε * d) < k1 + 1 := by
    simpa only [k1, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one
      (((j + 1 : ℕ) : ℝ) * τ / (ε * d))
  have split : ((j : ℝ) + 1) * τ / (ε * d) = j * τ / (ε * d) + τ / (ε * d) := by ring
  have one : 1 ≤ τ / (ε * d) := (one_le_div εd).mpr small
  have k01 : k0 < k1 := by
    have : (k0 : ℝ) < k1 := by linarith only [k0le, k1gt, split, one]
    exact_mod_cast this
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.cast_sub k01.le]
    linarith only [k0gt, k1le, split]
  · intro k hk
    have top : k0 + k ≤ k1 := by omega
    have topR : ((k0 + k : ℕ) : ℝ) ≤ k1 := by exact_mod_cast top
    have base : j * τ < ((k0 : ℝ) + 1) * (ε * d) := (div_lt_iff₀ εd).mp (Nat.lt_floor_add_one _)
    refine ⟨?_, ?_⟩
    · push_cast
      nlinarith only [base, mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) εd.le]
    · exact (mul_le_mul_of_nonneg_right topR εd.le).trans ((le_div_iff₀ εd).mp k1le)

/-- Uniform real bound for the Gaussian displacement term in a time block. -/
theorem cantor_block_gaussian {ε d h τ Dm : ℝ}
    (ε0 : 0 < ε) (d0 : 0 < d) (h0 : 0 < h) (τ0 : 0 < τ)
    {n : ℕ} (hn : 1 ≤ n) (ℓup : (n : ℝ) ≤ τ / (ε * d) + 1)
    {E : ℝ} (E0 : 0 ≤ E) (ED : E ≤ Dm) :
    tail d h n (E / ε) ≤ ENNReal.ofReal
      (2 * Real.exp (-((d / wide d h) * E ^ 2 / (2 * τ) / ε) + Dm ^ 2 * d / (2 * τ ^ 2))) := by
  set α := d / wide d h with hα
  have Wpos : 0 < wide d h := by unfold wide; positivity
  have α0 : 0 < α := div_pos d0 Wpos
  have α1 : α ≤ 1 := by rw [hα, div_le_one Wpos]; unfold wide; nlinarith only [sq_nonneg h]
  refine (tail_le h0 d0 hn (div_nonneg E0 ε0.le)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  rw [Real.exp_le_exp]
  have nW : (n : ℝ) * wide d h ≤ (τ + ε * d) / (ε * α) := by
    have W : wide d h = d / α := by rw [hα]; field_simp
    have e : (τ / (ε * d) + 1) * (d / α) = (τ + ε * d) / (ε * α) := by field_simp
    rw [W, ← e]
    exact mul_le_mul_of_nonneg_right ℓup (div_nonneg d0.le α0.le)
  have nWpos : 0 < (n : ℝ) * wide d h := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have τε : 0 < τ + ε * d := by positivity
  have step1 : α * E ^ 2 / (2 * ε * (τ + ε * d))
      ≤ (E / ε) ^ 2 / (2 * (n * wide d h)) := by
    have e : α * E ^ 2 / (2 * ε * (τ + ε * d))
        = (E / ε) ^ 2 / (2 * ((τ + ε * d) / (ε * α))) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have step2 : α * E ^ 2 / (2 * τ) / ε - Dm ^ 2 * d / (2 * τ ^ 2)
      ≤ α * E ^ 2 / (2 * ε * (τ + ε * d)) := by
    have inv : 1 / τ - ε * d / τ ^ 2 ≤ 1 / (τ + ε * d) := by
      rw [div_sub_div _ _ τ0.ne' (pow_ne_zero 2 τ0.ne'),
        div_le_div_iff₀ (by positivity) τε]
      have : 0 ≤ τ * (ε * d) ^ 2 := by positivity
      nlinarith only [this]
    have nn : 0 ≤ α * E ^ 2 / (2 * ε) := by positivity
    have m := mul_le_mul_of_nonneg_left inv nn
    have l1 : α * E ^ 2 / (2 * ε) * (1 / τ - ε * d / τ ^ 2)
        = α * E ^ 2 / (2 * τ) / ε - α * E ^ 2 * d / (2 * τ ^ 2) := by field_simp
    have l2 : α * E ^ 2 / (2 * ε) * (1 / (τ + ε * d))
        = α * E ^ 2 / (2 * ε * (τ + ε * d)) := by field_simp
    have l3 : α * E ^ 2 * d / (2 * τ ^ 2) ≤ Dm ^ 2 * d / (2 * τ ^ 2) := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ d0.le) (by positivity)
      exact (mul_le_of_le_one_left (sq_nonneg _) α1).trans (pow_le_pow_left₀ E0 ED 2)
    linarith only [m, l1, l2, l3]
  linarith only [step1, step2]

theorem exp_ofReal_rpow (x p : ℝ) :
    (ENNReal.ofReal (Real.exp x)) ^ p = ENNReal.ofReal (Real.exp (x * p)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos x), Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]

theorem one_add_growth_le_product {d A r x y : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : r ≤ A + x + y) :
    1 + d * r ≤ (1 + d * A) * Real.exp (d * x) * Real.exp (d * y) := by
  have one : 1 ≤ 1 + d * A := by linarith only [mul_nonneg hd hA]
  have hxy : 0 ≤ d * x + d * y := add_nonneg (mul_nonneg hd hx) (mul_nonneg hd hy)
  rw [mul_assoc, ← Real.exp_add]
  calc
    _ ≤ (1 + d * A) * (1 + (d * x + d * y)) := by
      have gain := mul_le_mul_of_nonneg_left hr hd
      linarith only [gain, mul_nonneg (mul_nonneg hd hA) hxy]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (d * x + d * y)]) (by linarith)

end
end Lip2105

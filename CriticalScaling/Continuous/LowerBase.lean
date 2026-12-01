import CriticalScaling.Jumps.Steps
import CriticalScaling.Continuous.UpperBase

/-! The lower bound: at least as many particles arrive as the formula predicts. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- A value below the cutoff is realised by strictly viable paths. -/
lemma viable_path {r : Growth} {t κ x c : ℝ} (ht : 0 ≤ t) (hκ : 0 < κ) (hc0 : 0 < c)
    (hi : ∀ z : Path, IntervalIntegrable (integrand r t z) volume 0 t)
    (hv : cutoffValue r κ t x < (c : EReal)) :
    ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t z b - cost r t z a < κ) ∧
      ∀ s ∈ Icc (0 : ℝ) t, cost r t z s < c := by
  have hc : ∀ z : Path, ContinuousOn (cost r t z) (Icc 0 t) := fun z =>
    cost_continuous (hi z) ht
  set H : Path → Set ℝ := fun z => hits r t κ z ∪ (Icc 0 t ∩ cost r t z ⁻¹' Ici c) with hH
  have compact : ∀ z, IsCompact (H z) := by
    intro z
    refine (hits_compact (hc z)).union (isCompact_Icc.of_isClosed_subset ?_ inter_subset_left)
    exact (hc z).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have inside : ∀ z, H z ⊆ Icc 0 t := by
    intro z u hu
    rcases hu with h | h
    · exact h.1
    · exact h.1
  set rule : Path → ℝ := fun z =>
    open Classical in if (H z).Nonempty then sInf (H z) else t with hrule
  have inmem : ∀ z, (H z).Nonempty → sInf (H z) ∈ H z := fun z h => (compact z).sInf_mem h
  have stopping : IsStoppingRule t rule := by
    constructor
    · intro z
      simp only [hrule]
      split
      · rename_i h
        exact inside z (inmem z h)
      · exact ⟨ht, le_rfl⟩
    · intro z w s hs hτ hpos
      have eq := cost_congr (r := r) (t := t) hs.1 hpos
      have transfer : ∀ u ≤ s, (u ∈ H z ↔ u ∈ H w) := by
        intro u hu
        constructor
        · rintro (⟨hut, a, ha, hk⟩ | ⟨hut, hk⟩)
          · refine Or.inl ⟨hut, a, ha, ?_⟩
            rwa [← eq u ⟨hut.1, hu⟩, ← eq a ⟨ha.1, le_trans ha.2 hu⟩]
          · refine Or.inr ⟨hut, ?_⟩
            show c ≤ cost r t w u
            rwa [← eq u ⟨hut.1, hu⟩]
        · rintro (⟨hut, a, ha, hk⟩ | ⟨hut, hk⟩)
          · refine Or.inl ⟨hut, a, ha, ?_⟩
            rwa [eq u ⟨hut.1, hu⟩, eq a ⟨ha.1, le_trans ha.2 hu⟩]
          · refine Or.inr ⟨hut, ?_⟩
            show c ≤ cost r t z u
            rwa [eq u ⟨hut.1, hu⟩]
      simp only [hrule] at hτ ⊢
      by_cases hz : (H z).Nonempty
      · rw [if_pos hz] at hτ ⊢
        have mz := inmem z hz
        have mw : sInf (H z) ∈ H w := (transfer _ hτ).mp mz
        have hw : (H w).Nonempty := ⟨_, mw⟩
        rw [if_pos hw]
        have le1 : sInf (H w) ≤ sInf (H z) := csInf_le (compact w).bddBelow mw
        have back : sInf (H w) ∈ H z :=
          (transfer _ (le_trans le1 hτ)).mpr (inmem w hw)
        exact le_antisymm (csInf_le (compact z).bddBelow back) le1
      · rw [if_neg hz] at hτ ⊢
        have hw : ¬ (H w).Nonempty := by
          rintro ⟨u, hu⟩
          exact hz ⟨u, (transfer u (le_trans (inside w hu).2 hτ)).mpr hu⟩
        rw [if_neg hw]
  have inner : sInf {v : EReal | ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
      (∀ a ∈ Icc (0 : ℝ) (rule z), action r t z a (rule z) < κ) ∧
      v = (action r t z 0 (rule z) : EReal)} < (c : EReal) := by
    refine lt_of_le_of_lt ?_ hv
    unfold cutoffValue
    exact le_sSup (show _ ∈ Set.range _ from ⟨⟨rule, stopping⟩, rfl⟩)
  obtain ⟨v, ⟨z, h0, h1, adm, rfl⟩, hlt⟩ := sInf_lt_iff.mp inner
  have empty : ¬ (H z).Nonempty := by
    intro ne
    have mem := inmem z ne
    have τ : rule z = sInf (H z) := by simp only [hrule]; rw [if_pos ne]
    have τI := inside z mem
    have zero : cost r t z 0 = 0 := by simp [cost]
    have val : action r t z 0 (rule z) = cost r t z (rule z) := by
      rw [action_eq (hi z) ⟨le_rfl, ht⟩ (τ ▸ τI), zero, sub_zero]
    have below : cost r t z (sInf (H z)) < c := by
      have := EReal.coe_lt_coe_iff.mp hlt
      rwa [val, τ] at this
    rcases mem with ⟨_, a, ha, hk⟩ | ⟨_, hk⟩
    · have := adm a (by rw [τ]; exact ha)
      rw [τ, action_eq (hi z) ⟨ha.1, le_trans ha.2 τI.2⟩ τI] at this
      exact absurd this (not_lt.mpr hk)
    · exact absurd below (not_lt.mpr hk)
  refine ⟨z, h0, h1, fun a b ha hab hbt => ?_, fun s hs => ?_⟩
  · by_contra hge
    exact empty ⟨b, Or.inl ⟨⟨le_trans ha hab, hbt⟩, a, ⟨ha, hab⟩, not_lt.mp hge⟩⟩
  · by_contra hge
    exact empty ⟨s, Or.inr ⟨hs, not_lt.mp hge⟩⟩

lemma log_one_add_lower {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hy)
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ y ^ 3 := pow_nonneg hy 3
  nlinarith only [this]

lemma log_one_sub_lower {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 1 / 2) :
    -(2 * y) ≤ Real.log (1 - y) := by
  have p : 0 < 1 - y := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos p)
  have : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith only [hy, h]
  linarith

/-- Subexponential prefactors become negligible for long enough sub-blocks. -/
lemma long_block {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ m : ℕ, 1 ≤ m ∧ Real.log (C * m) ≤ c * m := by
  set k : ℝ := (|Real.log C| + 2) / c with hk
  refine ⟨⌈k ^ 2⌉₊ + 1, Nat.le_add_left _ _, ?_⟩
  set m : ℝ := ((⌈k ^ 2⌉₊ + 1 : ℕ) : ℝ) with hm
  have m1 : 1 ≤ m := by
    rw [hm]; exact_mod_cast Nat.le_add_left 1 ⌈k ^ (2 : ℕ)⌉₊
  have m0 : 0 < m := lt_of_lt_of_le one_pos m1
  have s1 : 1 ≤ Real.sqrt m := by
    rw [Real.le_sqrt zero_le_one m0.le]; simpa using m1
  have sk : k ≤ Real.sqrt m := by
    have k0 : 0 ≤ k := div_nonneg (by positivity) hc.le
    rw [Real.le_sqrt k0 m0.le, hm]
    push_cast
    have := Nat.le_ceil (k ^ 2)
    linarith
  have lg : Real.log m ≤ 2 * Real.sqrt m := by
    have a := Real.log_le_self (Real.sqrt_nonneg m)
    rw [Real.log_sqrt m0.le] at a
    linarith
  have sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt m0.le
  rw [Real.log_mul hC.ne' m0.ne']
  have a : Real.log C ≤ |Real.log C| * Real.sqrt m :=
    le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) s1)
  have b : |Real.log C| + 2 ≤ c * Real.sqrt m := by
    have := (div_le_iff₀ hc).mp sk
    linarith
  have d := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg m)
  have e : c * Real.sqrt m * Real.sqrt m = c * m := by rw [mul_assoc, sq]
  nlinarith only [a, lg, d, e]

end

end Lip2105

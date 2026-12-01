import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A Lipschitz direction tracks the larger trace even when the sign changes in time. -/

namespace Lip2105

open Set
open scoped NNReal ENNReal

/-- Two separated time sets can be assigned opposite directions by a bounded Lipschitz
function. Apply this to the compact sets where a continuous jump is at least η and at most -η. -/
theorem exists_lipschitz_trace_direction {P N : Set ℝ} (hp : IsCompact P)
    (hn : IsClosed N) (hd : Disjoint P N) :
    ∃ (σ : ℝ → ℝ) (C : ℝ≥0), LipschitzWith C σ ∧
      (∀ s, -1 ≤ σ s ∧ σ s ≤ 1) ∧ (∀ s ∈ P, σ s = 1) ∧ ∀ s ∈ N, σ s = -1 := by
  rcases N.eq_empty_or_nonempty with hN | hN
  · refine ⟨fun _ => 1, 0, LipschitzWith.const _, fun _ => ⟨by norm_num, le_rfl⟩,
      fun _ _ => rfl, ?_⟩
    simp [hN]
  obtain ⟨d, hdpos, gap⟩ := Metric.exists_pos_forall_lt_edist hp hn hd
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hdpos
  let k : ℝ≥0 := 2 / d
  have hkd : (k : ℝ) * (d : ℝ) = 2 := by
    change ((2 / d : ℝ≥0) : ℝ) * (d : ℝ) = 2
    rw [NNReal.coe_div]
    norm_num [div_mul_cancel₀ _ hdreal.ne']
  let base (s : ℝ) := (k : ℝ) * Metric.infDist s N - 1
  have hbase : LipschitzWith k base := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (Metric.lipschitz_infDist_pt (s := N)).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    rw [Real.dist_eq]
    change |(k : ℝ) * Metric.infDist x N - 1 - ((k : ℝ) * Metric.infDist y N - 1)| ≤
      (k : ℝ) * dist x y
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg k.coe_nonneg]
    exact mul_le_mul_of_nonneg_left h k.coe_nonneg
  have hc : LipschitzWith k (fun _ : ℝ => (1 : ℝ)) :=
    (LipschitzWith.const _).weaken bot_le
  refine ⟨fun s => min 1 (base s), k, ?_, ?_, ?_, ?_⟩
  · simpa only [max_self] using hc.min hbase
  · intro s
    refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
    have h := mul_nonneg k.coe_nonneg (Metric.infDist_nonneg (x := s) (s := N))
    dsimp [base]
    linarith
  · intro s hs
    have hdN : (d : ℝ) ≤ Metric.infDist s N := by
      apply (Metric.le_infDist hN).mpr
      intro y hy
      have hg := gap s hs y hy
      rw [edist_nndist, ENNReal.coe_lt_coe] at hg
      exact (show (d : ℝ) < dist s y from by exact_mod_cast hg).le
    have hm := mul_le_mul_of_nonneg_left hdN k.coe_nonneg
    rw [hkd] at hm
    exact min_eq_left (by dsimp [base]; linarith)
  · intro s hs
    simp [base, Metric.infDist_zero_of_mem hs]

end Lip2105

import CriticalScaling.Jumps.MovingMonotone
import CriticalScaling.Interfaces.InterfaceLimits

/-! Finite nonnegative combinations of steps can cross, including at positive times. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped BigOperators

noncomputable section

/-- The interfaces can move independently, coincide, and cross. The base rate
and the nonnegative heights of the steps may vary continuously in time. -/
theorem crossing_steps_solution {ι : Type*} [Fintype ι]
    (γ c : ι → ℝ → ℝ) (base : ℝ → ℝ) {r0 R : ℝ}
    (hγ : ∀ j, Continuous (γ j)) (hc : ∀ j, Continuous (c j))
    (hc0 : ∀ j s, 0 ≤ c j s) (hbase : Continuous base)
    (h0 : 0 < r0) (hlow : ∀ s, r0 ≤ base s)
    (hcap : ∀ s, base s + ∑ j, c j s ≤ R) :
    Conclusion (fun s y => base s + ∑ j, c j s * (if y < γ j s then 0 else 1)) := by
  classical
  let step (z : ℝ) : ℝ := if z < 0 then 0 else 1
  have hm : Monotone step := by
    intro a b hab
    by_cases hb : b < 0
    · simp [step, hab.trans_lt hb, hb]
    · by_cases ha : a < 0 <;> simp [step, ha, hb]
  have hstep (z : ℝ) : 0 ≤ step z ∧ step z ≤ 1 := by
    by_cases h : z < 0 <;> simp [step, h]
  let r : Growth := fun s y => base s + ∑ j, c j s * step (y - γ j s)
  change Conclusion (fun s y => base s + ∑ j, c j s * (if y < γ j s then 0 else 1))
  suffices result : Conclusion r by
    convert result using 1
    ext s y
    simp [r, step, sub_neg]
  have hcCmp (s : ℝ) {u v : ι → ℝ} (h : ∀ j, u j ≤ v j) :
      ∑ j, c j s * u j ≤ ∑ j, c j s * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc0 j s)
  have hr : Measurable (Function.uncurry r) := by
    change Measurable (fun p : ℝ × ℝ => base p.1 + ∑ j, c j p.1 * step (p.2 - γ j p.1))
    exact (hbase.measurable.comp measurable_fst).add (Finset.measurable_fun_sum _
      fun j _ => ((hc j).measurable.comp measurable_fst).mul
        (hm.measurable.comp (measurable_snd.sub ((hγ j).measurable.comp measurable_fst))))
  have hb (s y : ℝ) : r0 ≤ r s y ∧ r s y ≤ R := by
    refine ⟨(hlow s).trans (le_add_of_nonneg_right ?_), ?_⟩
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc0 j s) (hstep _).1
    · have h := hcCmp s (u := fun j => step (y - γ j s)) (v := fun _ => 1)
        (fun j => (hstep _).2)
      simp only [mul_one] at h
      exact (add_le_add_right h _).trans (hcap s)
  have shift : GrowthShiftable r r0 R := by
    refine ⟨fun _ => 1, fun _ => 0, 0, 1, le_rfl, one_pos,
      fun _ => hasDerivAt_const _ _, measurable_const, fun _ => by norm_num,
      fun _ => by norm_num, fun δ hδ _ => ?_⟩
    have hj (j : ι) :
        ∃ qm qp : Growth, Continuous (Function.uncurry qm) ∧ Continuous (Function.uncurry qp) ∧
        (∀ s y, 0 ≤ qm s y ∧ qm s y ≤ step (y - γ j s) ∧
          step (y - γ j s) ≤ qp s y ∧ qp s y ≤ 1) ∧
        ∀ s y, qp s y ≤ qm s (y + δ) := by
      simpa only [one_mul, mul_one] using
        (moving_monotone_envelopes hm (hγ j) (Or.inl rfl) (le_refl (0 : ℝ))
          hstep hδ)
    choose qm qp qmc qpc bounds moved using hj
    let lo (s y : ℝ) := base s + ∑ j, c j s * qm j s y
    let hi (s y : ℝ) := base s + ∑ j, c j s * qp j s y
    have hloc : Continuous (Function.uncurry lo) := by
      change Continuous (fun p : ℝ × ℝ => base p.1 + ∑ j, c j p.1 * qm j p.1 p.2)
      exact (hbase.comp continuous_fst).add (continuous_finsetSum _
        fun j _ => ((hc j).comp continuous_fst).mul (qmc j))
    have hhic : Continuous (Function.uncurry hi) := by
      change Continuous (fun p : ℝ × ℝ => base p.1 + ∑ j, c j p.1 * qp j p.1 p.2)
      exact (hbase.comp continuous_fst).add (continuous_finsetSum _
        fun j _ => ((hc j).comp continuous_fst).mul (qpc j))
    refine ⟨lo, hi, hloc, hhic, ?_, ?_⟩
    · intro s y
      refine ⟨(hlow s).trans (le_add_of_nonneg_right ?_), ?_, ?_, ?_⟩
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc0 j s) (bounds j s y).1
      · exact add_le_add_right (hcCmp s (fun j => (bounds j s y).2.1)) _
      · exact add_le_add_right (hcCmp s (fun j => (bounds j s y).2.2.1)) _
      · have h := hcCmp s (u := fun j => qp j s y) (v := fun _ => 1)
          (fun j => (bounds j s y).2.2.2)
        simp only [mul_one] at h
        exact (add_le_add_right h _).trans (hcap s)
    · intro s y
      simpa only [mul_one] using add_le_add_right (hcCmp s (fun j => moved j s y)) (base s)
  exact path_sandwich_solution hr h0 hb (shift.pathSandwich h0 hr)

/-- A concrete crossing at time one. -/
theorem crossing_pair_solution :
    Conclusion (fun s y => 1 + (if y < s - 1 then 0 else 1) + (if y < 1 - s then 0 else 1)) := by
  let γ (j : Bool) (s : ℝ) := if j then 1 - s else s - 1
  have hγ (j : Bool) : Continuous (γ j) := by
    cases j
    · exact continuous_id.sub continuous_const
    · exact continuous_const.sub continuous_id
  simpa [γ, Fintype.sum_bool, add_comm, add_left_comm, add_assoc] using
    (crossing_steps_solution γ (fun _ _ => 1) (fun _ => 1) hγ
      (fun _ => continuous_const) (fun _ _ => zero_le_one) continuous_const
      (show (0 : ℝ) < 1 by norm_num) (fun _ => le_rfl) (R := 3)
      (fun _ => by norm_num))

end
end Lip2105

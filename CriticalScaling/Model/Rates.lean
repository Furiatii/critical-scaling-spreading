import CriticalScaling.Model.Statement

/-! The class of continuous rates. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- Continuous in nonnegative time and space, bounded between positive constants. -/
def ContinuousRate (r : Growth) : Prop :=
  ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
  ∃ rMin rMax : ℝ, 0 < rMin ∧ ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, rMin ≤ r s y ∧ r s y ≤ rMax

end

end Lip2105

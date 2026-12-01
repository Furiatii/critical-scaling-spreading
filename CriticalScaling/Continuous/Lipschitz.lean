import CriticalScaling.Continuous.Continuous

/-! The Lipschitz class is a special case. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

theorem lipschitz_solution : LipschitzStatement := fun r hr lip =>
  continuous_solution r hr ⟨lip.1, lip.2.1⟩

end

end Lip2105

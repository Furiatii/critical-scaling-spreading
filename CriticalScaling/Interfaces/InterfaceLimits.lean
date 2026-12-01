import CriticalScaling.Jumps.Periodic

/-! The critical limit follows from continuous envelopes and uniform path comparisons. -/

namespace Lip2105

open OMA.S_arxiv_2105_06985

theorem path_sandwich_solution {r : Growth} {r0 R : ℝ}
    (hm : Measurable (Function.uncurry r)) (hpos : 0 < r0)
    (hb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (sandwich : GrowthPathSandwich r r0 R) :
    Conclusion r :=
  conclusion_of_bounds r hm R
    (fun s _ y => by rw [abs_of_nonneg (hpos.le.trans (hb s y).1)]; exact (hb s y).2)
    (path_sandwich_upper hm hpos hb sandwich)
    (path_sandwich_lower hm hpos hb sandwich)

end Lip2105

import CriticalScaling.Continuous.Lipschitz

/-! The smooth growth rates in arXiv v2, Assumption 1, satisfy the regularity
used by the positive theorem. Only the spatial part of the gradient bound is needed. -/

namespace Lip2105

open Set OMA.S_arxiv_2105_06985

theorem lipschitzRate_of_contDiffOn {r : Growth}
    (hSmooth : ContDiffOn ℝ 1 (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)))
    (hBounds : ∃ rMin rMax : ℝ, 0 < rMin ∧
      ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, rMin ≤ r s y ∧ r s y ≤ rMax)
    (hGradient : ∃ B : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |deriv (r s) y| ≤ B) :
    LipschitzRate r := by
  refine ⟨hSmooth.continuousOn, hBounds, fun _ _ => ?_⟩
  obtain ⟨B, hB⟩ := hGradient
  refine ⟨B, fun s hs y y' => ?_⟩
  have hslice : ContDiffOn ℝ 1 (r s) univ :=
    (hSmooth.comp_contDiff (f := fun z : ℝ => (s, z))
      (contDiff_const.prodMk contDiff_id) (fun z => ⟨hs.1, mem_univ z⟩)).contDiffOn
  have hdiff := differentiableOn_univ.mp hslice.differentiableOn_one
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (f := r s) (s := univ)
      (fun z _ => hdiff z) (fun z _ => by simpa only [Real.norm_eq_abs] using hB s hs.1 z)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y') (mem_univ y))

end Lip2105

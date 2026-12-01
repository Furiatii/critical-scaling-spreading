import CriticalScaling.Counterexamples.MeshDependence
import CriticalScaling.Fronts.Convergence

/-! The sampled Borel environment also makes the rightmost particle
depend on the mesh. -/

namespace MeshSampling2105

open Set Filter MeasureTheory OMA.S_arxiv_2105_06985 Lip2105
open scoped Topology ENNReal

noncomputable section

/-- Edge of the finite critical profile at time 1 and cutoff 3. -/
def edge (q : Growth) : ℝ := sSup {y : ℝ | cutoffValue q 3 1 y ≠ ⊤}

theorem low_edge_le : edge low ≤ 29 / 10 := by
  let F : Set ℝ := {y | cutoffValue low 3 1 y ≠ ⊤}
  change sSup F ≤ _
  by_cases hF : F.Nonempty
  · apply csSup_le hF
    intro x hx
    have hB (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |low s y| ≤ 2 := by
      rw [abs_of_nonneg (zero_le_one.trans (bounds s y).1)]
      exact (bounds s y).2.1.trans (bounds s y).2.2
    obtain ⟨z, hz0, hz1, hv⟩ :=
      finite_profile_has_viable_path low low_continuous.measurable (κ := 3) (t := 1) zero_le_one hB hx
    have hact := hv 0 1 le_rfl zero_le_one le_rfl
    have hsq := sq_integrable z (a := 0) (b := 1) le_rfl zero_le_one
    have hi := integrand_integrable low_continuous.measurable hB zero_le_one z
    have hg : IntervalIntegrable (fun u => low (1 - u) (z.pos u)) volume 0 1 := by
      simpa only [integrand, sub_sub_cancel] using hsq.sub hi
    have hsep : cost low 1 z 1 = energy z 1 - ∫ u in (0 : ℝ)..1, low (1 - u) (z.pos u) :=
      intervalIntegral.integral_sub hsq hg
    rw [hsep, show cost low 1 z 0 = 0 by simp [cost], sub_zero] at hact
    have henergy : energy z 1 < 21 / 5 := by
      linarith only [hact, low_unit_growth z]
    have hdisp := disp_sq z (a := 0) (b := 1) le_rfl zero_le_one
    rw [hz0, hz1, energy_zero, sub_zero, sub_zero, zero_sub, neg_sq, mul_one] at hdisp
    by_contra! h
    have hlo := pow_le_pow_left₀ (show (0 : ℝ) ≤ 29 / 10 by norm_num) h.le 2
    nlinarith only [henergy, hdisp, hlo]
  · rw [Set.not_nonempty_iff_eq_empty.mp hF, Real.sSup_empty]
    norm_num

theorem high_edge_ge : 3 ≤ edge high := by
  let F : Set ℝ := {y | cutoffValue high 3 1 y ≠ ⊤}
  change 3 ≤ sSup F
  have hF : (3 : ℝ) ∈ F := by
    change cutoffValue high 3 1 3 ≠ ⊤
    rw [high_value_eq]
    exact EReal.coe_ne_top _
  refine le_csSup ⟨4, fun x hx => ?_⟩ hF
  have hB (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |high s y| ≤ 2 := by
    rw [abs_of_nonneg (zero_le_one.trans ((bounds s y).1.trans (bounds s y).2.1))]
    exact (bounds s y).2.2
  have hdisp := finite_profile_displacement high high_continuous.measurable (κ := 3) (t := 1) one_pos hB hx
  by_contra! h
  have hlo := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) h.le 2
  nlinarith only [hdisp, hlo]

/-- The event that all particles lie below the left tolerance threshold or
that at least one particle lies above the right threshold. -/
def frontDeviation (d h : ℝ) (K : ℕ) (v a : ℝ) : Set Tape :=
  {ω | (∀ j ∈ population K ω ⌊1 / (scale K * d)⌋₊, scale K * h * (j : ℝ) ≤ v - a) ∨
    (∃ j ∈ population K ω ⌊1 / (scale K * d)⌋₊, v + a < scale K * h * (j : ℝ))}

/-- Iterated convergence in probability of the rightmost position at time 1. -/
def HasFrontMeshLimit (q : Growth) (v : ℝ) : Prop :=
  ∀ a η : ℝ, 0 < a → 0 < η →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
        ∀ᶠ K : ℕ in atTop,
          tapeLaw q (Refute2105.law d) (scale K) d h (frontDeviation d h K v a) < ENNReal.ofReal η

theorem continuous_hasFrontMeshLimit (q : Growth) (hqm : Measurable (Function.uncurry q))
    (hqc : ContinuousRate q) : HasFrontMeshLimit q (edge q) := by
  intro a η ha hη
  obtain ⟨δ, hδ, h⟩ := rightmost_front_converges q hqm hqc
    (κ := 3) (t := 1) (by norm_num) one_pos ha hη
  exact ⟨δ, hδ, fun d x hd hdδ hx hxδ => h d x hd hdδ hx hxδ
    (Refute2105.law d) (Refute2105.law_valid hd)⟩

private lemma disjoint_tolerance_windows {u v : ℝ} (hne : u ≠ v) :
    ∃ a : ℝ, 0 < a ∧ ∀ d h : ℝ, ∀ K : ℕ,
      frontDeviation d h K u a ∪ frontDeviation d h K v a = univ := by
  let a := |u - v| / 3
  have ha : 0 < a := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hgap : u + a < v - a ∨ v + a < u - a := by
    rcases lt_or_gt_of_ne hne with h | h
    · left
      dsimp [a]
      rw [abs_of_neg (sub_neg.mpr h)]
      linarith only [h]
    · right
      dsimp [a]
      rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      linarith only [h]
  refine ⟨a, ha, fun d h K => Set.eq_univ_of_forall ?_⟩
  intro ω
  by_contra hn
  let pop := population K ω ⌊1 / (scale K * d)⌋₊
  let pos : ℤ → ℝ := fun j => scale K * h * (j : ℝ)
  have near (w : ℝ) (hw : ω ∉ frontDeviation d h K w a) :
      (∃ j ∈ pop, w - a < pos j) ∧ ∀ j ∈ pop, pos j ≤ w + a := by
    constructor
    · by_contra! hleft
      exact hw (Or.inl hleft)
    · intro j hj
      by_contra! hright
      exact hw (Or.inr ⟨j, hj, hright⟩)
  have hu := near u fun h => hn (Or.inl h)
  have hv := near v fun h => hn (Or.inr h)
  rcases hgap with hg | hg
  · obtain ⟨j, hj, hpos⟩ := hv.1
    exact (hg.trans hpos).not_ge (hu.2 j hj)
  · obtain ⟨j, hj, hpos⟩ := hu.1
    exact (hg.trans hpos).not_ge (hv.2 j hj)

private lemma matching_front_unique {r q : Growth} {u v : ℝ}
    (h : HasMatchingMeshes r q) (hr : HasFrontMeshLimit r u) (hq : HasFrontMeshLimit q v) :
    u = v := by
  by_contra hne
  obtain ⟨a, ha, cover⟩ := disjoint_tolerance_windows hne
  obtain ⟨δr, hδr, nearR⟩ := hr a (1 / 2) ha (by norm_num)
  obtain ⟨δq, hδq, nearQ⟩ := hq a (1 / 2) ha (by norm_num)
  obtain ⟨d, x, hd, hdδ, hx, hxδ, same⟩ := h (min δr δq) (lt_min hδr hδq)
  have hxδr := hxδ.trans_le (mul_le_mul_of_nonneg_right (min_le_left δr δq) hd.le)
  have hxδq := hxδ.trans_le (mul_le_mul_of_nonneg_right (min_le_right δr δq) hd.le)
  have er := nearR d x hd (hdδ.trans_le (min_le_left _ _)) hx hxδr
  have eq := nearQ d x hd (hdδ.trans_le (min_le_right _ _)) hx hxδq
  obtain ⟨K, hK, hA, hB⟩ := ((eventually_ge_atTop (2 : ℕ)).and (er.and eq)).exists
  let P := tapeLaw r (Refute2105.law d) (scale K) d x
  let A := frontDeviation d x K u a
  let B := frontDeviation d x K v a
  have hB' : P B < ENNReal.ofReal (1 / 2) := by
    change tapeLaw r (Refute2105.law d) (scale K) d x B < _
    rw [same K hK]
    exact hB
  have hone : P univ = 1 := by unfold P tapeLaw; exact measure_univ
  have hsum : (1 : ℝ≥0∞) ≤ P A + P B := by
    rw [← hone, ← cover d x K]
    exact measure_union_le _ _
  have hlt := ENNReal.add_lt_add (show P A < _ from hA) hB'
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hlt
  norm_num at hlt
  exact (hsum.trans_lt hlt).false

/-- The same good Borel witness also rules out a mesh-independent limit in
probability for the position of the rightmost particle. -/
theorem no_front_mesh_limit : ¬ ∃ v : ℝ, HasFrontMeshLimit sampledRate v := by
  rintro ⟨v, hv⟩
  have hl := matching_front_unique matching_low hv
    (continuous_hasFrontMeshLimit low low_continuous.measurable low_continuousRate)
  have hh := matching_front_unique matching_high hv
    (continuous_hasFrontMeshLimit high high_continuous.measurable high_continuousRate)
  linarith only [hl, hh, low_edge_le, high_edge_ge]

/-- Uniform joint convergence over the admissible mesh range would
imply the iterated convergence and also fails. -/
theorem no_joint_front_mesh_limit :
    ¬ ∃ v : ℝ, ∀ a η : ℝ, 0 < a → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ,
        ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
          ∀ K : ℕ, K₀ ≤ K →
            tapeLaw sampledRate (Refute2105.law d) (scale K) d h
              (frontDeviation d h K v a) < ENNReal.ofReal η := by
  rintro ⟨v, h⟩
  apply no_front_mesh_limit
  refine ⟨v, fun a η ha hη => ?_⟩
  obtain ⟨δ, hδ, K₀, hK⟩ := h a η ha hη
  exact ⟨δ, hδ, fun d x hd hdδ hx hxδ =>
    (eventually_ge_atTop K₀).mono (hK d x hd hdδ hx hxδ)⟩

end

end MeshSampling2105

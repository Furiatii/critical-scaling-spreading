import CriticalScaling.Interfaces.InterfaceChart
import Mathlib.Topology.TietzeExtension

/-! From extensions that are continuous on the closed regions of a time
slab to the global functions used in the envelope argument. -/

namespace Lip2105

open Set OMA.S_arxiv_2105_06985
open scoped NNReal

/-- The extensions only have to be continuous up to the boundaries of
their own regions. Time endpoints are used for continuity and separation.
The actual rate is free there within its global bounds. -/
theorem separated_chart_of_closed_regions {ι : Type*} {r : Growth} {a b spacing : ℝ}
    {γ : ι → ℝ → ℝ} {speed : ℝ≥0} (hab : a ≤ b) {X : Set ℝ} (hX : IsClosed X)
    (curveLip : ∀ j, LipschitzOnWith speed (γ j) (Icc a b))
    (hspacing : 0 < spacing)
    (sep : ∀ s ∈ Icc a b, ∀ i j, i ≠ j → spacing ≤ |γ i s - γ j s|)
    (q : (ι → Bool) → ℝ × ℝ → ℝ)
    (cont : ∀ σ, ContinuousOn (q σ) {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ X ∧ InterfaceSide γ p σ})
    (upper : ∀ p : ℝ × ℝ, p.1 ∈ Ioo a b → p.2 ∈ X →
      ∃ σ, InterfaceSide γ p σ ∧ r p.1 p.2 ≤ q σ p)
    (lower : ∀ p : ℝ × ℝ, p.1 ∈ Ioo a b → p.2 ∈ X → (∀ j, p.2 ≠ γ j p.1) →
      ∀ σ, InterfaceSide γ p σ → q σ p ≤ r p.1 p.2) :
    Nonempty (SeparatedInterfaceChart r (Icc a b) ι X) := by
  classical
  let cut (s : ℝ) := max a (min b s)
  have cutMem (s : ℝ) : cut s ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have cut_eq {s : ℝ} (h : s ∈ Icc a b) : cut s = s := by
    dsimp only [cut]
    rw [min_eq_right h.2, max_eq_right h.1]
  have cutLip : LipschitzWith 1 cut := by
    have h : LipschitzWith 1 (fun s : ℝ => s) := LipschitzWith.id
    have h' := ((h.const_min b).const_max a)
    simpa only [min_comm, max_comm] using h'
  let g (j : ι) (s : ℝ) := γ j (cut s)
  have glip (j : ι) : LipschitzWith speed (g j) := by
    apply LipschitzWith.of_dist_le_mul
    intro s u
    have h := (curveLip j).dist_le_mul (cut s) (cutMem s) (cut u) (cutMem u)
    have ht := cutLip.dist_le_mul s u
    rw [NNReal.coe_one, one_mul] at ht
    exact h.trans (mul_le_mul_of_nonneg_left ht speed.coe_nonneg)
  have geq {s : ℝ} (hs : s ∈ Icc a b) (j : ι) : g j s = γ j s := by
    dsimp only [g]
    rw [cut_eq hs]
  have sideEq {p : ℝ × ℝ} (hs : p.1 ∈ Icc a b) (σ : ι → Bool) :
      InterfaceSide g p σ ↔ InterfaceSide γ p σ := by
    unfold InterfaceSide
    simp only [geq hs]
  let side (σ : ι → Bool) := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ X ∧ InterfaceSide g p σ}
  have sideClosed (σ : ι → Bool) : IsClosed (side σ) := by
    change IsClosed ((Prod.fst ⁻¹' Icc a b) ∩ ((Prod.snd ⁻¹' X) ∩
      {p : ℝ × ℝ | InterfaceSide g p σ}))
    refine (isClosed_Icc.preimage continuous_fst).inter ((hX.preimage continuous_snd).inter ?_)
    have hEq : {p : ℝ × ℝ | InterfaceSide g p σ} =
        ⋂ j : ι, {p : ℝ × ℝ | if σ j then g j p.1 ≤ p.2 else p.2 ≤ g j p.1} := by
      ext p
      simp only [InterfaceSide, mem_ofPred_eq, mem_iInter]
    rw [hEq]
    refine isClosed_iInter (fun j => ?_)
    have hc : Continuous (fun p : ℝ × ℝ => g j p.1) :=
      (glip j).continuous.comp continuous_fst
    cases h : σ j
    · simpa only [h, Bool.false_eq_true, if_false] using isClosed_le continuous_snd hc
    · simpa only [h, if_true] using isClosed_le hc continuous_snd
  have existsExt (σ : ι → Bool) :
      ∃ ext : ℝ × ℝ → ℝ, Continuous ext ∧ ∀ p ∈ side σ, ext p = q σ p := by
    let D := side σ
    have hsub : D = {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ X ∧ InterfaceSide γ p σ} := by
      ext p
      change (p.1 ∈ Icc a b ∧ p.2 ∈ X ∧ InterfaceSide g p σ) ↔
        (p.1 ∈ Icc a b ∧ p.2 ∈ X ∧ InterfaceSide γ p σ)
      exact and_congr_right (fun h => and_congr_right (fun _ => sideEq h σ))
    have hcont : ContinuousOn (q σ) D := hsub.symm ▸ cont σ
    let F : C(D, ℝ) := ⟨fun p => q σ p, continuousOn_iff_continuous_domRestrict.mp hcont⟩
    obtain ⟨ext, he⟩ := F.exists_restrict_eq (sideClosed σ)
    exact ⟨ext, ext.continuous, fun p hp => by
      have h := congrArg (fun f : C(D, ℝ) => f ⟨p, hp⟩) he
      exact h⟩
  choose ext hExt hEq using existsExt
  refine ⟨⟨g, ext, speed, spacing, hspacing, glip, hExt, ?_, ?_, ?_⟩⟩
  · intro s hs i j h
    rw [geq hs, geq hs]
    exact sep s hs i j h
  · intro p hp hx
    rw [interior_Icc] at hp
    have hc := Ioo_subset_Icc_self hp
    obtain ⟨σ, hσ, h⟩ := upper p hp hx
    have hg := (sideEq hc σ).mpr hσ
    exact ⟨σ, hg, by simpa only [hEq σ p ⟨hc, hx, hg⟩] using h⟩
  · intro p hp hx hne σ hσ
    rw [interior_Icc] at hp
    have hc := Ioo_subset_Icc_self hp
    rw [hEq σ p ⟨hc, hx, hσ⟩]
    exact lower p hp hx (fun j => by simpa only [geq hc] using hne j) σ ((sideEq hc σ).mp hσ)

end Lip2105

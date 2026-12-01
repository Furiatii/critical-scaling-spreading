import CriticalScaling.Interfaces.InterfaceComparison
import CriticalScaling.Interfaces.InterfaceCriterion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Spreading in the presence of a finite family of separated moving interfaces. -/

namespace Lip2105

open Set OMA.S_arxiv_2105_06985
open scoped NNReal

/-- Continuous extensions of the spatial regions on a time window. On an
interface the value can be as high as the greater of the two traces. -/
structure SeparatedInterfaceChart (r : Growth) (I : Set ℝ) (ι : Type*) (X : Set ℝ) where
  curve : ι → ℝ → ℝ
  ext : (ι → Bool) → ℝ × ℝ → ℝ
  speed : ℝ≥0
  spacing : ℝ
  spacing_pos : 0 < spacing
  curve_lip : ∀ j, LipschitzWith speed (curve j)
  ext_cont : ∀ σ, Continuous (ext σ)
  separated : ∀ s ∈ I, ∀ i j, i ≠ j → spacing ≤ |curve i s - curve j s|
  upper : ∀ p : ℝ × ℝ, p.1 ∈ interior I → p.2 ∈ X → ∃ σ, InterfaceSide curve p σ ∧ r p.1 p.2 ≤ ext σ p
  lower : ∀ p : ℝ × ℝ, p.1 ∈ interior I → p.2 ∈ X → (∀ j, p.2 ≠ curve j p.1) →
    ∀ σ, InterfaceSide curve p σ → ext σ p ≤ r p.1 p.2

private lemma chart_side_const {ι : Type*} {r : Growth} {X : Set ℝ} {a b : ℝ}
    (C : SeparatedInterfaceChart r (Icc a b) ι X) {s : ℝ} (hs : s ∈ Icc a b) (j i : ι) :
    interfaceSideAt C.curve (s, C.curve j s) i =
      interfaceSideAt C.curve (a, C.curve j a) i := by
  by_cases h : i = j
  · subst i
    simp [interfaceSideAt]
  let D (u : ℝ) := C.curve j u - C.curve i u
  have hD : Continuous D := ((C.curve_lip j).continuous).sub ((C.curve_lip i).continuous)
  have hn (u : ℝ) (hu : u ∈ Icc a s) : D u ≠ 0 := by
    intro he
    have hsep := C.separated u ⟨hu.1, hu.2.trans hs.2⟩ j i (Ne.symm h)
    change C.spacing ≤ |D u| at hsep
    rw [he, abs_zero] at hsep
    exact C.spacing_pos.not_ge hsep
  have hzero : ∀ p ∈ Icc a s, D p ≠ 0 := hn
  change decide (C.curve i s ≤ C.curve j s) = decide (C.curve i a ≤ C.curve j a)
  suffices heq : 0 ≤ D s ↔ 0 ≤ D a by
    have hb : C.curve i s ≤ C.curve j s ↔ C.curve i a ≤ C.curve j a :=
      sub_nonneg.symm.trans (heq.trans sub_nonneg)
    simp only [hb]
  constructor <;> intro hpos <;> by_contra! hneg
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc hs.1 hD.continuousOn
      (show (0 : ℝ) ∈ Icc (D a) (D s) from ⟨hneg.le, hpos⟩)
    exact hzero u hu he
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hs.1 hD.continuousOn
      (show (0 : ℝ) ∈ Icc (D s) (D a) from ⟨hneg.le, hpos⟩)
    exact hzero u hu he

private lemma chart_update_near {ι : Type*} [DecidableEq ι] {r : Growth} {X : Set ℝ} {a b s y : ℝ}
    (C : SeparatedInterfaceChart r (Icc a b) ι X) (hs : s ∈ Icc a b) (j : ι)
    (near : |y - C.curve j s| < C.spacing) (bit : Bool) :
    Function.update (interfaceSideAt C.curve (s, y)) j bit =
      Function.update (interfaceSideAt C.curve (a, C.curve j a)) j bit := by
  funext i
  by_cases h : i = j
  · simp [h]
  rw [Function.update_of_ne h, Function.update_of_ne h, ← chart_side_const C hs j i]
  have hsep := C.separated s hs i j h
  change decide (C.curve i s ≤ y) = decide (C.curve i s ≤ C.curve j s)
  by_cases hj : C.curve i s ≤ C.curve j s
  · rw [abs_of_nonpos (sub_nonpos.mpr hj)] at hsep
    have h1 := (abs_lt.mp near).1
    have hy : C.curve i s ≤ y := by linarith only [hsep, h1]
    simp [hj, hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hj))] at hsep
    have h1 := (abs_lt.mp near).2
    have hy : ¬C.curve i s ≤ y := by linarith only [hsep, h1]
    simp [hj, hy]

theorem chart_displacement_field {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Growth} {X : Set ℝ} {a b η : ℝ}
    (C : SeparatedInterfaceChart r (Icc a b) ι X) (hη : 0 < η) :
    ∃ (A : Growth) (L : ℝ≥0), LipschitzWith L (Function.uncurry A) ∧
      (∀ s y, |A s y| ≤ (Fintype.card ι : ℝ)) ∧
      (∀ s ∈ Icc a b, ∀ y, |A s y| ≤ 1) ∧
      ∀ s ∈ Icc a b, ∀ y j, |y - C.curve j s| ≤ C.spacing / 4 →
        let atCurve := fun q => C.ext (Function.update (interfaceSideAt C.curve (s, y)) j q)
          (s, C.curve j s)
        (η < atCurve true - atCurve false → A s y = 1) ∧
        (η < atCurve false - atCurve true → A s y = -1) := by
  let B (j : ι) (b : Bool) (s : ℝ) :=
    C.ext (Function.update (interfaceSideAt C.curve (a, C.curve j a)) j b) (s, C.curve j s)
  let J (j : ι) (s : ℝ) := B j true s - B j false s
  let P (j : ι) := Icc a b ∩ {s | η ≤ J j s}
  let N (j : ι) := Icc a b ∩ {s | J j s ≤ -η}
  have Bc (j : ι) (b : Bool) : Continuous (B j b) :=
    (C.ext_cont _).comp (continuous_id.prodMk (C.curve_lip j).continuous)
  have Jc (j : ι) : Continuous (J j) := (Bc j true).sub (Bc j false)
  have ex (j : ι) := exists_lipschitz_trace_direction
    (P := P j) (N := N j)
    (isCompact_Icc.inter_right (isClosed_le continuous_const (Jc j)))
    (isClosed_Icc.inter (isClosed_le (Jc j) continuous_const))
    (Set.disjoint_left.mpr (fun s hs ht => by
      have h1 : η ≤ J j s := hs.2
      have h2 : J j s ≤ -η := ht.2
      linarith only [h1, h2, hη]))
  choose σ K hK hB hP hN using ex
  let W := Finset.univ.sup K
  have hσ (j : ι) : LipschitzWith W (σ j) := (hK j).weaken (Finset.le_sup (Finset.mem_univ j))
  obtain ⟨A, L, hA, hA0, hA1, hAp⟩ := exists_separated_interface_field C.spacing_pos
    C.curve_lip hσ (fun j s => abs_le.mpr (hB j s)) C.separated
  refine ⟨A, L, hA, hA0, hA1, ?_⟩
  intro s hs y j hy
  have hsmall : |y - C.curve j s| < C.spacing := by linarith only [hy, C.spacing_pos]
  have ht (b : Bool) :
      C.ext (Function.update (interfaceSideAt C.curve (s, y)) j b) (s, C.curve j s) =
        B j b s := congrArg (fun σ => C.ext σ (s, C.curve j s)) (chart_update_near C hs j hsmall b)
  dsimp
  rw [ht true, ht false, hAp s hs y j hy]
  constructor
  · exact fun h => hP j s ⟨hs, h.le⟩
  · intro h
    have hn : J j s ≤ -η := by change B j true s - B j false s ≤ -η; linarith only [h]
    exact hN j s ⟨hs, hn⟩

theorem finite_uniform_oscillation {ι : Type*} [Fintype ι]
    (Q : ι → ℝ × ℝ → ℝ) (hQ : ∀ σ, Continuous (Q σ)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {e : ℝ} (he : 0 < e) :
    ∃ ell > 0, ∀ σ p w, p ∈ K → w ∈ K → dist p w ≤ ell → |Q σ p - Q σ w| ≤ e := by
  classical
  have hc : Continuous (fun p σ => Q σ p) := continuous_pi hQ
  have huc := hK.uniformContinuousOn_of_continuous (s := K) hc.continuousOn
  obtain ⟨ell, hell, h⟩ := Metric.uniformContinuousOn_iff_le.mp huc e he
  exact ⟨ell, hell, fun σ p w hp hw hd => by
    simpa only [Real.dist_eq] using (dist_pi_le_iff he.le).mp (h p hp w hw hd) σ⟩

end Lip2105

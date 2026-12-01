import CriticalScaling.Interfaces.InterfaceNullCuts

/-! Lipschitz interfaces that cross or merge, with a contact set whose time
boundary has measure zero. The proof groups coinciding curves on each surviving time slab. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped NNReal

/-- Instantes na fronteira do conjunto de contato de algum par de curvas. -/
def ContactBoundary {ι : Type} (γ : ι → ℝ → ℝ) : Set ℝ :=
  ⋃ i, ⋃ j, frontier {s | γ i s = γ j s}

/-- The open region described by `σ` exists at time `s`. On a group of coinciding
curves this keeps only the two outer traces. -/
def RealizedSide {ι : Type} (γ : ι → ℝ → ℝ) (s : ℝ) (σ : ι → Bool) : Prop :=
  ∃ z : ℝ, ∀ j, if σ j then γ j s < z else z < γ j s

private theorem contact_const_on {ι : Type} {γ : ι → ℝ → ℝ}
    (hγ : ∀ i, Continuous (γ i)) {l u : ℝ}
    (outside : ∀ s ∈ Icc l u, s ∉ ContactBoundary γ)
    {s v : ℝ} (hs : s ∈ Icc l u) (hv : v ∈ Icc l u)
    (i j : ι) (he : γ i s = γ j s) : γ i v = γ j v := by
  let D := {x | γ i x = γ j x}
  have hD : IsClosed D := isClosed_eq (hγ i) (hγ j)
  have inside : ∀ x ∈ Icc l u, x ∉ frontier D := by
    intro x hx h
    apply outside x hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,h⟩⟩
  have split : Icc l u ⊆ interior D ∪ Dᶜ := by
    intro x hx
    by_cases hd : x ∈ D
    · apply Or.inl
      by_contra hi
      apply inside x hx
      exact ⟨subset_closure hd, hi⟩
    · exact Or.inr hd
  have hsi : s ∈ interior D := by
    by_contra hi
    exact inside s hs ⟨subset_closure he, hi⟩
  have hdis : Disjoint (interior D) Dᶜ :=
    Set.disjoint_left.mpr fun _ h hx => hx (interior_subset h)
  change v ∈ D
  exact interior_subset
    (IsPreconnected.subset_left_of_subset_union isOpen_interior hD.isOpen_compl
      hdis split ⟨s,hs,hsi⟩ isPreconnected_Icc hv)

private theorem realized_same_bit {ι : Type} {γ : ι → ℝ → ℝ} {s : ℝ} {σ : ι → Bool}
    (hr : RealizedSide γ s σ) {i j : ι} (h : γ i s = γ j s) : σ i = σ j := by
  obtain ⟨z, hz⟩ := hr
  have hi := hz i
  have hj := hz j
  cases hsi : σ i <;> cases hsj : σ j <;>
    simp only [hsi, hsj, Bool.false_eq_true, if_false, if_true] at hi hj ⊢
  all_goals linarith only [hi,hj,h]

private theorem surviving_contact_chart {ι : Type} [Fintype ι] {r : Growth}
    {γ : ι → ℝ → ℝ} {L : ℝ≥0} {q : (ι → Bool) → ℝ × ℝ → ℝ}
    (hγ : ∀ j, LipschitzWith L (γ j)) (hq : ∀ σ, Continuous (q σ))
    (upper : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ,
      ∃ σ, RealizedSide γ s σ ∧ InterfaceSide γ (s, y) σ ∧ r s y ≤ q σ (s, y))
    (lower : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ, (∀ j, y ≠ γ j s) →
      ∀ σ, InterfaceSide γ (s, y) σ → q σ (s, y) ≤ r s y)
    {l u : ℝ} (hlu : l ≤ u) {X : Set ℝ}
    (outside : ∀ s ∈ Icc l u, s ∉ ContactBoundary γ) :
    ∃ (β : Type) (_ : Fintype β), Nonempty (SeparatedInterfaceChart r (Icc l u) β X) := by
  classical
  let S : Setoid ι := Setoid.ker fun i => γ i l
  let β := Quotient S
  let cls : ι → β := Quotient.mk S
  let rep : β → ι := Quotient.out
  let _ : Finite β := Finite.of_surjective cls Quotient.mk_surjective
  let _ : Fintype β := Fintype.ofFinite β
  have clsRep (j : β) : cls (rep j) = j := Quotient.out_eq j
  have eqBase (i : ι) : γ (rep (cls i)) l = γ i l := Quotient.exact (clsRep (cls i))
  have eqRep (i : ι) {s : ℝ} (hs : s ∈ Icc l u) : γ (rep (cls i)) s = γ i s :=
    contact_const_on (fun j => (hγ j).continuous) outside ⟨le_rfl,hlu⟩ hs _ _ (eqBase i)
  have neRep (i j : β) (hne : i ≠ j) {s : ℝ} (hs : s ∈ Icc l u) :
      γ (rep i) s ≠ γ (rep j) s := by
    intro he
    have h := contact_const_on (fun j => (hγ j).continuous) outside hs ⟨le_rfl,hlu⟩ _ _ he
    have h' : cls (rep i) = cls (rep j) := Quotient.sound h
    rw [clsRep,clsRep] at h'
    exact hne h'
  have each (i j : β) : ∃ d > (0 : ℝ), ∀ s ∈ Icc l u, i ≠ j →
      d ≤ |γ (rep i) s - γ (rep j) s| := by
    by_cases he : i = j
    · exact ⟨1,one_pos,fun _ _ h => (h he).elim⟩
    let f (s : ℝ) := |γ (rep i) s - γ (rep j) s|
    have hf : Continuous f := (((hγ (rep i)).continuous).sub (hγ (rep j)).continuous).abs
    obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨l, le_rfl,hlu⟩ hf.continuousOn
    exact ⟨f s,abs_pos.mpr (sub_ne_zero.mpr (neRep i j he hs)),fun v hv _ => hmin hv⟩
  choose d hd hdist using each
  let F := insert 1 (Finset.univ.image fun ij : β × β => d ij.1 ij.2)
  have hn : F.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let m := F.min' hn
  have hm : 0 < m := by
    have hh : m ∈ F := F.min'_mem hn
    rcases Finset.mem_insert.mp hh with h | h
    · rw [h]; exact one_pos
    · obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact hd i j
  let lift (τ : β → Bool) (i : ι) := τ (cls i)
  refine ⟨β,inferInstance,⟨⟨fun j => γ (rep j),fun τ => q (lift τ),L,m,hm,
    fun j => hγ (rep j),fun τ => hq (lift τ),?_,?_,?_⟩⟩⟩
  · intro s hs i j hij
    have hi : d i j ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    exact (F.min'_le _ hi).trans (hdist i j s hs hij)
  · intro p hp _
    have hs := interior_subset hp
    obtain ⟨σ,hr,hside,hu⟩ := upper p.1 (outside _ hs) p.2
    let τ (j : β) := σ (rep j)
    have he : lift τ = σ := funext fun i => realized_same_bit hr (eqRep i hs)
    exact ⟨τ,fun j => hside (rep j),by simpa only [he] using hu⟩
  · intro p hp _ hne τ side
    have hs := interior_subset hp
    apply lower p.1 (outside _ hs) p.2
    · intro i
      rw [← eqRep i hs]
      exact hne (cls i)
    · intro i
      have h := side (cls i)
      change (if τ (cls i) then γ (rep (cls i)) p.1 ≤ p.2 else
        p.2 ≤ γ (rep (cls i)) p.1) at h
      rw [eqRep i hs] at h
      exact h


private theorem contact_cut_atlas {ι κ : Type} [Fintype ι] {r : Growth} {r0 t : ℝ}
    {γ : ι → ℝ → ℝ} {L : ℝ≥0} {q : (ι → Bool) → ℝ × ℝ → ℝ}
    (hγ : ∀ j, LipschitzWith L (γ j)) (hq : ∀ σ, Continuous (q σ))
    (upper : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ,
      ∃ σ, RealizedSide γ s σ ∧ InterfaceSide γ (s, y) σ ∧ r s y ≤ q σ (s, y))
    (lower : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ, (∀ j, y ≠ γ j s) →
      ∀ σ, InterfaceSide γ (s, y) σ → q σ (s, y) ≤ r s y)
    (F : Finset κ) (a b : κ → ℝ)
    (hcover : ContactBoundary γ ∩ Icc 0 t ⊆ ⋃ i ∈ F, Ioo (a i) (b i)) :
    HasSeparatedTimeSlabs (fun s y => by
      classical
      exact if s ∈ Icc 0 t \ ⋃ i ∈ F, Ioo (a i) (b i) then r s y else r0) := by
  classical
  intro T radius hT _
  let U := ⋃ i ∈ F, Ioo (a i) (b i)
  let D := Icc 0 t \ U
  let r' : Growth := fun s y => if s ∈ D then r s y else r0
  change ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (β : J → Type) (_ : ∀ j, Fintype (β j)) (l u : J → ℝ),
    (Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j))) ∧
    (∀ s ∈ Icc 0 T, ∃ j, s ∈ Icc (l j) (u j)) ∧
    (∀ j, Nonempty (SeparatedInterfaceChart r' (Icc (l j) (u j)) (β j)
      (Icc (-radius) radius)))
  let cuts : Finset ℝ := insert 0 (insert t (insert T ((F.image a) ∪ (F.image b))))
  have c0 : 0 ∈ cuts := by simp [cuts]
  have ct : t ∈ cuts := by simp [cuts]
  have cT : T ∈ cuts := by simp [cuts]
  have cut_contains {v : ℝ} (hv : v ∈ F.image a ∪ F.image b) : v ∈ cuts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
  have ca (i : κ) (hi : i ∈ F) : a i ∈ cuts :=
    cut_contains (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  have cb (i : κ) (hi : i ∈ F) : b i ∈ cuts :=
    cut_contains (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  have prod_mem (p : ℝ × ℝ) : p ∈ cuts.product cuts ↔ p.1 ∈ cuts ∧ p.2 ∈ cuts := by
    rcases p with ⟨x,y⟩
    exact Finset.mem_product
  let blocks := (cuts.product cuts).filter
    (fun p : ℝ × ℝ => p.1 ≤ p.2 ∧ ∀ c ∈ cuts, c ∉ Ioo p.1 p.2)
  let J := ↥blocks
  have point (s : ℝ) (hs : s ∈ cuts) : (s,s) ∈ blocks := by
    simp only [blocks, Finset.mem_filter, prod_mem]
    exact ⟨⟨hs,hs⟩,le_rfl,fun c _ hc => (not_lt_of_ge hc.2.le) hc.1⟩
  let _ : Nonempty J := ⟨⟨(0,0),point 0 c0⟩⟩
  let l (j : J) := j.val.1
  let u (j : J) := j.val.2
  have data (j : J) : (l j ∈ cuts ∧ u j ∈ cuts) ∧
      l j ≤ u j ∧ ∀ c ∈ cuts, c ∉ Ioo (l j) (u j) := by
    simpa only [l,u,blocks,Finset.mem_filter,prod_mem] using j.property
  have disj : Pairwise fun i j : J => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro s hi hj
    have hl : l i = l j := by
      rcases lt_trichotomy (l i) (l j) with h | h | h
      · exact ((data i).2.2 _ (data j).1.1 ⟨h,hj.1.trans hi.2⟩).elim
      · exact h
      · exact ((data j).2.2 _ (data i).1.1 ⟨h,hi.1.trans hj.2⟩).elim
    have hu : u i = u j := by
      rcases lt_trichotomy (u i) (u j) with h | h | h
      · exact ((data j).2.2 _ (data i).1.2 ⟨hj.1.trans hi.2,h⟩).elim
      · exact h
      · exact ((data i).2.2 _ (data j).1.2 ⟨hi.1.trans hj.2,h⟩).elim
    exact hne (Subtype.ext (Prod.ext hl hu))
  have cover : ∀ s ∈ Icc 0 T, ∃ j : J, s ∈ Icc (l j) (u j) := by
    intro s hs
    let A := cuts.filter (fun x => x ≤ s)
    let B := cuts.filter (fun x => s ≤ x)
    have hA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨c0,hs.1⟩⟩
    have hB : B.Nonempty := ⟨T,Finset.mem_filter.mpr ⟨cT,hs.2⟩⟩
    let x := A.max' hA
    let y := B.min' hB
    obtain ⟨hx,hxs⟩ := Finset.mem_filter.mp (A.max'_mem hA)
    obtain ⟨hy,hsy⟩ := Finset.mem_filter.mp (B.min'_mem hB)
    have hb : (x,y) ∈ blocks := by
      simp only [blocks, Finset.mem_filter, prod_mem]
      refine ⟨⟨hx,hy⟩,hxs.trans hsy,?_⟩
      intro c hc h
      rcases le_total c s with hcs | hsc
      · exact (not_lt_of_ge (A.le_max' _ (Finset.mem_filter.mpr ⟨hc,hcs⟩))) h.1
      · exact (not_lt_of_ge (B.min'_le _ (Finset.mem_filter.mpr ⟨hc,hsc⟩))) h.2
    exact ⟨⟨(x,y),hb⟩,hxs,hsy⟩
  have oneChart (j : J) : ∃ (β : Type) (_ : Fintype β),
      Nonempty (SeparatedInterfaceChart r' (Icc (l j) (u j)) β
        (Icc (-radius) radius)) := by
    by_cases h : ∃ s ∈ Ioo (l j) (u j), s ∈ D
    · obtain ⟨s,hs,hsD⟩ := h
      have same {v : ℝ} (hv : v ∈ Ioo (l j) (u j)) {c : ℝ} (hc : c ∈ cuts) :
          (c < s ↔ c < v) ∧ (s < c ↔ v < c) := by
        rcases le_or_gt c (l j) with hl | hl
        · have h1 := hl.trans_lt hs.1
          have h2 := hl.trans_lt hv.1
          simp [h1,h2,not_lt_of_ge h1.le,not_lt_of_ge h2.le]
        · have hu : u j ≤ c := le_of_not_gt fun hr => (data j).2.2 c hc ⟨hl,hr⟩
          have h1 := hs.2.trans_le hu
          have h2 := hv.2.trans_le hu
          simp [h1,h2,not_lt_of_ge h1.le,not_lt_of_ge h2.le]
      have allD : Ioo (l j) (u j) ⊆ D := by
        intro v hv
        have h0 : 0 ≤ v := by
          have h' : ¬ s < 0 := not_lt_of_ge hsD.1.1
          exact le_of_not_gt (fun hbad => h' ((same hv c0).2.mpr hbad))
        have ht : v ≤ t := by
          have h' : ¬ t < s := not_lt_of_ge hsD.1.2
          exact le_of_not_gt (fun hbad => h' ((same hv ct).1.mpr hbad))
        refine ⟨⟨h0,ht⟩,?_⟩
        intro hbad
        obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp hbad
        exact hsD.2 (mem_iUnion₂.mpr ⟨i,hi,(same hv (ca i hi)).1.mpr hv'.1,
          (same hv (cb i hi)).2.mpr hv'.2⟩)
      have Dclosed : IsClosed D :=
        isClosed_Icc.inter (isOpen_biUnion fun i _ => isOpen_Ioo).isClosed_compl
      have allD' : Icc (l j) (u j) ⊆ D := by
        rw [← closure_Ioo (hs.1.trans hs.2).ne]
        exact closure_minimal allD Dclosed
      have outside : ∀ v ∈ Icc (l j) (u j), v ∉ ContactBoundary γ :=
        fun v hv hn => (allD' hv).2 (hcover ⟨hn,(allD' hv).1⟩)
      obtain ⟨β, hβ, ⟨C⟩⟩ :=
        surviving_contact_chart hγ hq upper lower (data j).2.1 outside
          (X := Icc (-radius) radius)
      refine ⟨β,hβ,⟨⟨C.curve,C.ext,C.speed,C.spacing,C.spacing_pos,C.curve_lip,
        C.ext_cont,C.separated,?_,?_⟩⟩⟩
      · intro p hp hx
        simpa only [r',if_pos (allD' (interior_subset hp))] using C.upper p hp hx
      · intro p hp hx hn τ hτ
        simpa only [r',if_pos (allD' (interior_subset hp))] using C.lower p hp hx hn τ hτ
    · have eq (p : ℝ × ℝ) (hp : p.1 ∈ interior (Icc (l j) (u j))) : r' p.1 p.2 = r0 := by
        rw [interior_Icc] at hp
        exact if_neg (fun hv => h ⟨p.1,hp,hv⟩)
      refine ⟨Empty,inferInstance,⟨⟨fun i => i.elim,fun _ _ => r0,0,1,one_pos,
        fun i => i.elim,fun _ => continuous_const,fun _ _ i => i.elim,?_,?_⟩⟩⟩
      · intro p hp _
        exact ⟨fun i => i.elim,fun i => i.elim,(eq p hp).le⟩
      · intro p hp _ _ _ _
        exact (eq p hp).ge
  choose β hβ hc using oneChart
  exact ⟨J,inferInstance,inferInstance,β,hβ,l,u,disj,cover,hc⟩


/-- Meta principal. -/
theorem contact_interfaces_solution {ι : Type} [Fintype ι] {r : Growth} {r0 R : ℝ}
    (γ : ι → ℝ → ℝ) (L : ℝ≥0) (q : (ι → Bool) → ℝ × ℝ → ℝ)
    (hr : Measurable (Function.uncurry r)) (h0 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (hγ : ∀ j, LipschitzWith L (γ j)) (hq : ∀ σ, Continuous (q σ))
    (null : volume (ContactBoundary γ) = 0)
    (upper : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ,
      ∃ σ, RealizedSide γ s σ ∧ InterfaceSide γ (s, y) σ ∧ r s y ≤ q σ (s, y))
    (lower : ∀ s ∉ ContactBoundary γ, ∀ y : ℝ, (∀ j, y ≠ γ j s) →
      ∀ σ, InterfaceSide γ (s, y) σ → q σ (s, y) ≤ r s y) :
    Conclusion r := by
  classical
  have closed : IsClosed (ContactBoundary γ) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_frontier
  let N (t : ℝ) := (ContactBoundary γ ∩ Icc 0 t) ∪ {0,t}
  apply compact_null_cut_interfaces_solution hr h0 rb N
  · intro t _
    have h1 : volume (ContactBoundary γ ∩ Icc 0 t) = 0 :=
      measure_mono_null inter_subset_left null
    have h2 : volume ({0,t} : Set ℝ) = 0 := by
      simpa using ((Set.finite_singleton t).insert 0).measure_zero (μ := volume)
    exact ⟨(isCompact_Icc.inter_left closed).union ((Set.finite_singleton t).insert 0).isCompact, measure_union_null h1 h2,
      Or.inr (by simp),Or.inr (by simp)⟩
  · intro t ht κ F a b hcover
    let U := ⋃ i ∈ F, Ioo (a i) (b i)
    let D := Icc 0 t \ U
    let r' : Growth := fun s y => if s ∈ D then r s y else r0
    have hD : MeasurableSet D := measurableSet_Icc.diff
      (isOpen_biUnion (fun i _ => isOpen_Ioo)).measurableSet
    have hR : r0 ≤ R := (rb 0 0).1.trans (rb 0 0).2
    refine ⟨r',Measurable.ite (measurable_fst hD) hr measurable_const,
      contact_cut_atlas hγ hq upper lower F a b (fun _ hx => hcover (Or.inl hx)),
      ?_,?_⟩
    · intro s y
      by_cases h : s ∈ D
      · simpa only [r',if_pos h] using rb s y
      · simp only [r',if_neg h,le_refl,true_and]
        exact hR
    · intro s hs hn y
      exact if_pos ⟨hs,hn⟩


/-- A band with rate 2 between two curves that cross at time 1: jumps of opposite
signs, outside the scope of `crossing_steps_solution`. -/
noncomputable def crossingBand : Growth :=
  fun s y => if min (s - 1) (1 - s) < y ∧ y < max (s - 1) (1 - s) then 2 else 1

/-- The crossing band as an application of the general theorem. -/
theorem crossingBand_solution : Conclusion crossingBand := by
  classical
  let γ (j : Bool) (s : ℝ) := if j then 1 - s else s - 1
  let q (σ : Bool → Bool) (_ : ℝ × ℝ) : ℝ := if σ false ≠ σ true then 2 else 1
  have left (s : ℝ) : γ false s = s - 1 := rfl
  have right (s : ℝ) : γ true s = 1 - s := rfl
  have hγ (j : Bool) : LipschitzWith 1 (γ j) := by
    apply LipschitzWith.of_dist_le_mul
    intro s u
    cases j <;> simp only [left, right, NNReal.coe_one, one_mul, Real.dist_eq]
    · rw [show s - 1 - (u - 1) = s - u by ring]
    · rw [show 1 - s - (1 - u) = -(s - u) by ring, abs_neg]
  have eq01 : {s | γ false s = γ true s} = ({1} : Set ℝ) := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff, left, right]
    constructor <;> intro h <;> linarith only [h]
  have eq10 : {s | γ true s = γ false s} = ({1} : Set ℝ) := by
    simpa only [eq_comm] using eq01
  have hf : frontier ({1} : Set ℝ) = {1} := by
    rw [frontier, isClosed_singleton.closure_eq]
    have hi : interior ({1} : Set ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have he : s ∈ ({1} : Set ℝ) := interior_subset hs
      change s = 1 at he
      subst s
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior 1 hs
      have hmem : 1 + δ / 2 ∈ Metric.ball 1 δ := by
        rw [Metric.mem_ball, Real.dist_eq, show 1 + δ / 2 - 1 = δ / 2 by ring,
          abs_of_pos (by positivity)]
        linarith only [hδ]
      have h : 1 + δ / 2 ∈ ({1} : Set ℝ) := interior_subset (hsub hmem)
      change 1 + δ / 2 = 1 at h
      linarith only [hδ,h]
    rw [hi, sdiff_empty]
  have hc : ContactBoundary γ = ({1} : Set ℝ) := by
    ext s
    simp only [ContactBoundary, mem_iUnion]
    constructor
    · rintro ⟨i,j,h⟩
      cases i <;> cases j
      · simp at h
      · simpa only [eq01, hf] using h
      · simpa only [eq10, hf] using h
      · simp at h
    · intro h
      refine ⟨false,true,?_⟩
      simpa only [eq01, hf] using h
  let D : Set (ℝ × ℝ) := {p | min (p.1 - 1) (1 - p.1) < p.2 ∧
    p.2 < max (p.1 - 1) (1 - p.1)}
  have cl : Continuous (fun p : ℝ × ℝ => p.1 - 1) := continuous_fst.sub continuous_const
  have cr : Continuous (fun p : ℝ × ℝ => 1 - p.1) := continuous_const.sub continuous_fst
  have hd : MeasurableSet D :=
    (measurableSet_lt (cl.min cr).measurable measurable_snd).inter
      (measurableSet_lt measurable_snd (cl.max cr).measurable)
  have hr : Measurable (Function.uncurry crossingBand) :=
    Measurable.ite hd measurable_const measurable_const
  have rb (s y : ℝ) : 1 ≤ crossingBand s y ∧ crossingBand s y ≤ 2 := by
    unfold crossingBand
    split <;> norm_num
  have rate_eq (s y : ℝ) :
      crossingBand s y = if (γ false s < y ∧ y < γ true s) ∨
        (γ true s < y ∧ y < γ false s) then 2 else 1 := by
    unfold crossingBand
    rw [← left, ← right]
    congr 1
    rw [min_lt_iff, lt_max_iff]
    apply propext
    constructor
    · rintro ⟨h₁ | h₁, h₂ | h₂⟩
      · exact False.elim (lt_asymm h₁ h₂)
      · exact Or.inl ⟨h₁,h₂⟩
      · exact Or.inr ⟨h₁,h₂⟩
      · exact False.elim (lt_asymm h₁ h₂)
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · exact ⟨Or.inl ha,Or.inr hb⟩
      · exact ⟨Or.inr ha,Or.inl hb⟩
  apply contact_interfaces_solution γ 1 q hr (by norm_num) rb hγ (fun _ => continuous_const)
    (by rw [hc]; simp)
  · intro s _ y
    let σ (j : Bool) : Bool := decide (γ j s < y)
    have side : InterfaceSide γ (s,y) σ := by
      intro j
      change (if decide (γ j s < y) then γ j s ≤ y else y ≤ γ j s)
      by_cases h : γ j s < y
      · simpa [h] using h.le
      · simpa [h] using le_of_not_gt h
    have hrz : RealizedSide γ s σ := by
      by_cases h₁ : γ false s < y <;> by_cases h₂ : γ true s < y
      · refine ⟨max (γ false s) (γ true s) + 1, fun j => ?_⟩
        cases j <;> simp only [σ, h₁, h₂, decide_true, if_true]
        · linarith only [le_max_left (γ false s) (γ true s)]
        · linarith only [le_max_right (γ false s) (γ true s)]
      · have hh : γ false s < γ true s := h₁.trans_le (le_of_not_gt h₂)
        refine ⟨(γ false s + γ true s) / 2, fun j => ?_⟩
        cases j <;> simp only [σ, h₁, h₂, decide_true, decide_false, Bool.false_eq_true,
          if_true, if_false] <;> linarith only [hh]
      · have hh : γ true s < γ false s := h₂.trans_le (le_of_not_gt h₁)
        refine ⟨(γ false s + γ true s) / 2, fun j => ?_⟩
        cases j <;> simp only [σ, h₁, h₂, decide_true, decide_false, Bool.false_eq_true,
          if_true, if_false] <;> linarith only [hh]
      · refine ⟨min (γ false s) (γ true s) - 1, fun j => ?_⟩
        cases j <;> simp only [σ, h₁, h₂, decide_false, Bool.false_eq_true, if_false]
        · linarith only [min_le_left (γ false s) (γ true s)]
        · linarith only [min_le_right (γ false s) (γ true s)]
    refine ⟨σ, hrz, side, ?_⟩
    by_cases h₁ : γ false s < y <;> by_cases h₂ : γ true s < y
    · rw [rate_eq]
      simp [q, σ, h₁, h₂, not_lt_of_ge h₁.le, not_lt_of_ge h₂.le]
    · simpa [q, σ, h₁, h₂] using (rb s y).2
    · simpa [q, σ, h₁, h₂] using (rb s y).2
    · rw [rate_eq]
      simp [q, σ, h₁, h₂]
  · intro s _ y hy σ side
    have f := side false
    have g := side true
    have hf := hy false
    have hg := hy true
    cases h₁ : σ false <;> cases h₂ : σ true
    · simpa [q, h₁, h₂] using (rb s y).1
    · simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at f g
      have h : (γ false s < y ∧ y < γ true s) ∨ (γ true s < y ∧ y < γ false s) :=
        Or.inr ⟨lt_of_le_of_ne g (Ne.symm hg), lt_of_le_of_ne f hf⟩
      rw [rate_eq, if_pos h]
      simp [q,h₁,h₂]
    · simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at f g
      have h : (γ false s < y ∧ y < γ true s) ∨ (γ true s < y ∧ y < γ false s) :=
        Or.inl ⟨lt_of_le_of_ne f (Ne.symm hf), lt_of_le_of_ne g hg⟩
      rw [rate_eq, if_pos h]
      simp [q,h₁,h₂]
    · simpa [q, h₁, h₂] using (rb s y).1



end Lip2105

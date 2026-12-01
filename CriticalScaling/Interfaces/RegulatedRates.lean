import CriticalScaling.Interfaces.InterfaceSlabs
import CriticalScaling.Interfaces.InterfaceStability

/-! Stationary regulated rates and approximation by finite step rates. -/

namespace Lip2105

open Set Filter MeasureTheory OMA.S_arxiv_2105_06985
open scoped NNReal Topology

def OpenStepCell (F : Finset ℝ) (σ : F → Bool) (x : ℝ) : Prop :=
  ∀ c : F, if σ c then c.val < x else x < c.val

private lemma step_cell_signs {F : Finset ℝ} {σ : F → Bool} {x y z : ℝ}
    (hx : OpenStepCell F σ x) (hy : OpenStepCell F σ y) (hz : z ∈ F) :
    (z < x ↔ z < y) ∧ (x < z ↔ y < z) := by
  let c : F := ⟨z,hz⟩
  have h1 := hx c
  have h2 := hy c
  cases h : σ c
  · simp only [h,Bool.false_eq_true,if_false] at h1 h2
    change x < z at h1
    change y < z at h2
    simp [h1,h2,not_lt_of_ge h1.le,not_lt_of_ge h2.le]
  · simp only [h,if_true] at h1 h2
    change z < x at h1
    change z < y at h2
    simp [h1,h2,not_lt_of_ge h1.le,not_lt_of_ge h2.le]

/-- A finite subdivision makes the oscillation small on every open cell.
Adding the endpoints and the centers of a finite cover is enough. -/
theorem regulated_finite_oscillation {r left right : ℝ → ℝ} {minus plus ε : ℝ}
    (hleft : ∀ x, Tendsto r (𝓝[<] x) (𝓝 (left x)))
    (hright : ∀ x, Tendsto r (𝓝[>] x) (𝓝 (right x)))
    (hminus : Tendsto r atBot (𝓝 minus)) (hplus : Tendsto r atTop (𝓝 plus))
    (he : 0 < ε) :
    ∃ F : Finset ℝ, ∀ σ x y, OpenStepCell F σ x → OpenStepCell F σ y → |r x - r y| ≤ ε := by
  classical
  have close {v : ℝ} {f : Filter ℝ} (h : Tendsto r f (𝓝 v)) :
      ∀ᶠ s in f, |r s - v| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h (ε / 2) (by positivity)
  obtain ⟨l,hl⟩ := eventually_atBot.mp (close hminus)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (close hplus)
  let A := max |l| |u| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have haL : -A ≤ l := by linarith only [le_max_left |l| |u|,neg_abs_le l]
  have haR : u ≤ A := by linarith only [le_max_right |l| |u|,le_abs_self u]
  have neighborhoods (x : ℝ) :
      (∃ a < x, ∀ y ∈ Ioo a x, |r y - left x| < ε / 2) ∧
      (∃ b > x, ∀ y ∈ Ioo x b, |r y - right x| < ε / 2) :=
    ⟨mem_nhdsLT_iff_exists_Ioo_subset.mp (close (hleft x)),
     mem_nhdsGT_iff_exists_Ioo_subset.mp (close (hright x))⟩
  have hlc (x : ℝ) := (neighborhoods x).1
  have hrc (x : ℝ) := (neighborhoods x).2
  choose a ha ha' using hlc
  choose b hb hb' using hrc
  have cover : Icc (-A) A ⊆ ⋃ x : ℝ, Ioo (a x) (b x) :=
    fun x _ => mem_iUnion.mpr ⟨x,ha x,hb x⟩
  obtain ⟨G,hG⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) cover
  let F := insert (-A) (insert A ((G.image a ∪ G) ∪ G.image b))
  refine ⟨F,?_⟩
  intro σ x y hx hy
  have leftCut : -A ∈ F := by simp [F]
  have rightCut : A ∈ F := by simp [F]
  have addCut {v : ℝ} (hv : v ∈ (G.image a ∪ G) ∪ G.image b) : v ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have bound {v : ℝ} (hx' : |r x - v| < ε / 2) (hy' : |r y - v| < ε / 2) :
      |r x - r y| ≤ ε := by
    have h := abs_sub_le (r x) v (r y)
    rw [abs_sub_comm v (r y)] at h
    linarith only [h,hx',hy']
  rcases lt_or_ge x (-A) with h | h
  · have hy' := (step_cell_signs hx hy leftCut).2.mp h
    exact bound (hl x (h.le.trans haL)) (hl y (hy'.le.trans haL))
  rcases lt_or_ge A x with h' | h'
  · have hy' := (step_cell_signs hx hy rightCut).1.mp h'
    exact bound (hu x (haR.trans h'.le)) (hu y (haR.trans hy'.le))
  obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp (hG ⟨h,h'⟩)
  have vLeft : a v ∈ F :=
    addCut (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image_of_mem a hv)))))
  have vRight : b v ∈ F :=
    addCut (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem b hv)))
  have vMid : v ∈ F := addCut (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hv))))
  have hyvL := (step_cell_signs hx hy vLeft).1.mp hxv.1
  have hyvR := (step_cell_signs hx hy vRight).2.mp hxv.2
  have hvery : x < v ∨ v < x := by
    have hs := hx (⟨v,vMid⟩ : F)
    split at hs
    · exact Or.inr hs
    · exact Or.inl hs
  rcases hvery with hlt | hgt
  · have hy_lt := (step_cell_signs hx hy vMid).2.mp hlt
    exact bound (ha' v x ⟨hxv.1,hlt⟩) (ha' v y ⟨hyvL,hy_lt⟩)
  · have hy_gt := (step_cell_signs hx hy vMid).1.mp hgt
    exact bound (hb' v x ⟨hgt,hxv.2⟩) (hb' v y ⟨hy_gt,hyvR⟩)


private noncomputable def stepLeft (F : Finset ℝ) (x : ℝ) (c : F) : Bool :=
  decide (c.val < x)

private noncomputable def stepRight (F : Finset ℝ) (x : ℝ) (c : F) : Bool :=
  decide (c.val ≤ x)

private lemma eventually_stepLeft (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, OpenStepCell F (stepLeft F x) y := by
  apply eventually_all.mpr
  intro c
  by_cases h : c.val < x
  · filter_upwards [(lt_mem_nhds h).filter_mono
      (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds)] with y hy
    simpa [stepLeft,h] using hy
  · filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x)] with y hy
    have hy' : y < c.val := (show y < x from hy).trans_le (le_of_not_gt h)
    simpa [stepLeft,h] using hy'

private lemma eventually_stepRight (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, OpenStepCell F (stepRight F x) y := by
  apply eventually_all.mpr
  intro c
  by_cases h : c.val ≤ x
  · filter_upwards [self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hy
    have hy' : c.val < y := h.trans_lt (show x < y from hy)
    simpa [stepRight,h] using hy'
  · filter_upwards [(gt_mem_nhds (lt_of_not_ge h)).filter_mono
      (show 𝓝[>] x ≤ 𝓝 x from nhdsWithin_le_nhds)] with y hy
    simpa [stepRight,h] using hy

private lemma measurable_finite_signature {ι : Type} [Fintype ι]
    (f : ℝ → ι → Bool) (hf : ∀ i, MeasurableSet {x | f x i = true})
    (c : (ι → Bool) → ℝ) : Measurable (fun x => c (f x)) := by
  classical
  have single (σ : ι → Bool) : MeasurableSet {x | f x = σ} := by
    have eq : {x | f x = σ} = ⋂ i, {x | f x i = σ i} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, funext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro i
    cases h : σ i
    · have he : {x | f x i = false} = {x | f x i = true}ᶜ := by
        ext x
        cases f x i <;> simp
      rw [he]
      exact (hf i).compl
    · exact hf i
  intro s _
  have eq : (fun x => c (f x)) ⁻¹' s =
      ⋃ σ : {v : ι → Bool // c v ∈ s}, {x | f x = σ.val} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    constructor
    · exact fun hx => ⟨⟨f x,hx⟩,rfl⟩
    · rintro ⟨⟨v,hv⟩,rfl⟩
      exact hv
  rw [eq]
  exact MeasurableSet.iUnion (fun σ => single σ.val)

private lemma step_separation (F : Finset ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j : F, i ≠ j → d ≤ |i.val - j.val| := by
  classical
  let pair := (F.product F).filter fun p : ℝ × ℝ => p.1 ≠ p.2
  let distances := insert 1 (pair.image fun p => |p.1 - p.2|)
  have hn : distances.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let d := distances.min' hn
  refine ⟨d,?_,?_⟩
  · have hd : d ∈ distances := distances.min'_mem hn
    rcases Finset.mem_insert.mp hd with h|h
    · rw [h]; exact one_pos
    · obtain ⟨p,hp,h⟩ := Finset.mem_image.mp h
      rw [← h]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  · intro i j hij
    apply distances.min'_le
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    have hpair : (i.val,j.val) ∈ F.product F :=
      Finset.mem_product.mpr ⟨i.property,j.property⟩
    exact ⟨(i.val,j.val),Finset.mem_filter.mpr ⟨hpair,fun h => hij (Subtype.ext h)⟩,rfl⟩

/-- Approximation preserves the upper trace condition by clipping the rate
at each cut to the greater of its two neighboring step values. -/
theorem regulated_trace_preserving_approx {r left right : ℝ → ℝ} {r0 R ε : ℝ}
    (hr : Measurable r) (rb : ∀ x, r0 ≤ r x ∧ r x ≤ R)
    (hleft : ∀ x, Tendsto r (𝓝[<] x) (𝓝 (left x)))
    (hright : ∀ x, Tendsto r (𝓝[>] x) (𝓝 (right x)))
    (trace : ∀ x, r x ≤ max (left x) (right x)) (he : 0 ≤ ε)
    {F : Finset ℝ}
    (osc : ∀ σ x y, OpenStepCell F σ x → OpenStepCell F σ y → |r x - r y| ≤ ε) :
    ∃ q : ℝ → ℝ, Measurable q ∧ HasSeparatedTimeSlabs (fun _ x => q x) ∧
      (∀ x, r0 ≤ q x ∧ q x ≤ R) ∧ (∀ x, |r x - q x| ≤ ε) := by
  classical
  let inhabited (σ : F → Bool) := ∃ x, OpenStepCell F σ x
  let value (σ : F → Bool) := if h : inhabited σ then r h.choose else r0
  have hv (σ : F → Bool) : r0 ≤ value σ ∧ value σ ≤ R := by
    by_cases h : inhabited σ
    · simpa only [value,dif_pos h] using rb h.choose
    · rw [show value σ = r0 from dif_neg h]
      exact ⟨le_rfl, (rb 0).1.trans (rb 0).2⟩
  have hvc {σ : F → Bool} {y : ℝ} (hy : OpenStepCell F σ y) : |r y - value σ| ≤ ε := by
    have h : inhabited σ := ⟨y,hy⟩
    rw [show value σ = r h.choose from dif_pos h]
    exact osc σ y h.choose hy h.choose_spec
  let l (x : ℝ) := value (stepLeft F x)
  let u (x : ℝ) := value (stepRight F x)
  let q (x : ℝ) := if x ∈ F then min (r x) (max (l x) (u x)) else l x
  have ml : Measurable l := by
    apply measurable_finite_signature
    intro i
    have eq : {x | stepLeft F x i = true} = Ioi i.val := by
      ext x
      simp [stepLeft]
    rw [eq]
    exact measurableSet_Ioi
  have mu : Measurable u := by
    apply measurable_finite_signature
    intro i
    have eq : {x | stepRight F x i = true} = Ici i.val := by
      ext x
      simp [stepRight]
    rw [eq]
    exact measurableSet_Ici
  have mq : Measurable q := Measurable.ite F.finite_toSet.measurableSet (hr.min (ml.max mu)) ml
  have hb (x : ℝ) : r0 ≤ q x ∧ q x ≤ R := by
    by_cases h : x ∈ F
    · rw [show q x = min (r x) (max (l x) (u x)) from if_pos h]
      exact ⟨le_min (rb x).1 ((hv _).1.trans (le_max_left _ _)),
        (min_le_left _ _).trans (rb x).2⟩
    · rw [show q x = l x from if_neg h]
      exact hv _
  let γ (j : F) (_ : ℝ) := j.val
  have sl (x t : ℝ) : InterfaceSide γ (t,x) (stepLeft F x) := by
    intro i
    by_cases h : i.val < x
    · simpa [γ,stepLeft,h] using h.le
    · simpa [γ,stepLeft,h] using le_of_not_gt h
  have su (x t : ℝ) : InterfaceSide γ (t,x) (stepRight F x) := by
    intro i
    by_cases h : i.val ≤ x
    · simp [γ,stepRight,h]
    · simpa [γ,stepRight,h] using (lt_of_not_ge h).le
  have openL (x : ℝ) (h : x ∉ F) : OpenStepCell F (stepLeft F x) x := by
    intro i
    by_cases h' : i.val < x
    · simp [stepLeft,h']
    · have ne : x ≠ i.val := fun h'' => h (h''.symm ▸ i.property)
      simpa [stepLeft,h'] using lt_of_le_of_ne (le_of_not_gt h') ne
  have htraceL (x : ℝ) : left x ≤ l x + ε := by
    apply le_of_tendsto (hleft x)
    filter_upwards [eventually_stepLeft F x] with y hy
    have h := (abs_le.mp (hvc hy)).2
    linarith only [h]
  have htraceR (x : ℝ) : right x ≤ u x + ε := by
    apply le_of_tendsto (hright x)
    filter_upwards [eventually_stepRight F x] with y hy
    have h := (abs_le.mp (hvc hy)).2
    linarith only [h]
  refine ⟨q,mq,?_,hb,?_⟩
  · intro t radius ht _
    obtain ⟨d,hd,spacing⟩ := step_separation F
    refine ⟨Unit,inferInstance,inferInstance,fun _ => F,fun _ => inferInstance,
      fun _ => 0,fun _ => t,fun i j h => (h (Subsingleton.elim i j)).elim,
      fun s hs => ⟨(),hs⟩,fun _ => ⟨⟨γ,fun σ _ => value σ,0,d,hd,
        fun _ => LipschitzWith.const _,fun _ => continuous_const,
        fun _ _ => spacing,?_,?_⟩⟩⟩
    · intro p _ _
      by_cases h : p.2 ∈ F
      · rw [show q p.2 = min (r p.2) (max (l p.2) (u p.2)) from if_pos h]
        rcases le_total (l p.2) (u p.2) with hlu | hul
        · exact ⟨stepRight F p.2,su p.2 p.1,(min_le_right _ _).trans_eq (max_eq_right hlu)⟩
        · exact ⟨stepLeft F p.2,sl p.2 p.1,(min_le_right _ _).trans_eq (max_eq_left hul)⟩
      · exact ⟨stepLeft F p.2,sl p.2 p.1,(if_neg h : q p.2 = l p.2).le⟩
    · intro p _ _ hne σ hs
      have hf : p.2 ∉ F := fun h => hne ⟨p.2,h⟩ rfl
      have eq : σ = stepLeft F p.2 := by
        funext i
        have hx := hs i
        change (if σ i then i.val ≤ p.2 else p.2 ≤ i.val) at hx
        cases h : σ i
        · simp only [h,Bool.false_eq_true,if_false] at hx
          simp [stepLeft,not_lt_of_ge hx]
        · simp only [h,if_true] at hx
          have hi : i.val < p.2 := lt_of_le_of_ne hx (Ne.symm (hne i))
          simp [stepLeft,hi]
      rw [eq,show q p.2 = l p.2 from if_neg hf]
  · intro x
    by_cases h : x ∈ F
    · rw [show q x = min (r x) (max (l x) (u x)) from if_pos h]
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      have hr' : r x ≤ max (l x) (u x) + ε :=
        (trace x).trans (max_le (htraceL x |>.trans (add_le_add_left (le_max_left _ _) ε))
          (htraceR x |>.trans (add_le_add_left (le_max_right _ _) ε)))
      rcases le_total (r x) (max (l x) (u x)) with h'|h'
      · rw [min_eq_left h',sub_self]
        exact he
      · rw [min_eq_right h']
        linarith only [hr']
    · rw [show q x = l x from if_neg h]
      exact hvc (openL x h)

/-- The critical scaling formula holds for stationary regulated rates with
finite end limits and with values at jumps bounded by the greater trace. -/
theorem regulated_spatial_solution {r left right : ℝ → ℝ} {r0 R minus plus : ℝ}
    (hr : Measurable r) (h0 : 0 < r0) (rb : ∀ x, r0 ≤ r x ∧ r x ≤ R)
    (hleft : ∀ x, Tendsto r (𝓝[<] x) (𝓝 (left x)))
    (hright : ∀ x, Tendsto r (𝓝[>] x) (𝓝 (right x)))
    (hminus : Tendsto r atBot (𝓝 minus)) (hplus : Tendsto r atTop (𝓝 plus))
    (trace : ∀ x, r x ≤ max (left x) (right x)) :
    Conclusion (fun _ y => r y) := by
  have hmeas : Measurable (Function.uncurry fun _ y : ℝ => r y) := hr.comp measurable_snd
  apply path_sandwich_solution hmeas h0 (fun _ => rb)
  apply path_sandwich_of_uniform_approx hmeas h0 (fun _ => rb)
  intro ε he
  obtain ⟨F,osc⟩ := regulated_finite_oscillation hleft hright hminus hplus he
  obtain ⟨q,hq,chart,hb,dist⟩ := regulated_trace_preserving_approx hr rb hleft hright trace he.le osc
  have hq' : Measurable (Function.uncurry fun _ y : ℝ => q y) := hq.comp measurable_snd
  exact ⟨fun _ y => q y,hq',path_sandwich_of_separated_time_slabs hq' h0 (fun _ => hb) chart,
    fun _ => dist⟩



end Lip2105

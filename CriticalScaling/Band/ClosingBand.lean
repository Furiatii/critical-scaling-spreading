import CriticalScaling.Interfaces.InterfaceSlabs
import CriticalScaling.Interfaces.InterfaceStability
import Mathlib.MeasureTheory.Measure.Regular

/-! Opposite jumps across a band whose jump heights vanish when it closes.
The set of contact times and its boundary can have positive measure. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped NNReal

/-- The rate inside an open band, with background rate one. -/
noncomputable def closingContactBand (left right height : ℝ → ℝ) (s x : ℝ) : ℝ :=
  if left s < x ∧ x < right s then 1 + height s else 1

/-- A centered band whose jump height is its half-width. -/
noncomputable def vanishingContactBand (f : ℝ → ℝ) : Growth :=
  closingContactBand (fun s => -f s) f f

private lemma measurable_contact_band {left right c : ℝ → ℝ}
    (hl : Continuous left) (hu : Continuous right) (hc : Continuous c) :
    Measurable (Function.uncurry (closingContactBand left right c)) := by
  have l := hl.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have u := hu.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  exact Measurable.ite
    ((measurableSet_lt l.measurable measurable_snd).inter
      (measurableSet_lt measurable_snd u.measurable))
    (measurable_const.add (hc.measurable.comp measurable_fst)) measurable_const

private lemma equal_mesh_covers {t w : ℝ} (hw : 0 < w) :
    ∀ s ∈ Icc 0 t, ∃ i : Fin (⌊t/w⌋₊ + 1),
      s ∈ Icc ((i.val : ℝ)*w) (((i.val : ℝ)+1)*w) := by
  intro s hs
  have hdiv : 0 ≤ s/w := div_nonneg hs.1 hw.le
  have hfloor : ⌊s/w⌋₊ < ⌊t/w⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hw.le))
  exact ⟨⟨⌊s/w⌋₊,hfloor⟩, (le_div_iff₀ hw).mp (Nat.floor_le hdiv),
    ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (s/w))).le⟩

private lemma equal_mesh_disjoint {w : ℝ} (hw : 0 < w) (N : ℕ) :
    Pairwise fun i j : Fin N =>
      Disjoint (Ioo ((i.val : ℝ)*w) (((i.val : ℝ)+1)*w))
        (Ioo ((j.val : ℝ)*w) (((j.val : ℝ)+1)*w)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro s hi hj
  rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with h | h
  · have hcast : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcast hw.le).trans hj.1.le)) hi.2
  · have hcast : (j.val : ℝ)+1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcast hw.le).trans hi.1.le)) hj.2

private lemma separated_band_atlas {left right c : ℝ → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L left) (hu : LipschitzWith L right)
    (hc : Continuous c) (hc0 : ∀ s, 0 ≤ c s)
    {δ : ℝ} (hδ : 0 < δ) (zero : ∀ s, right s - left s ≤ δ → c s = 0) :
    HasSeparatedTimeSlabs (closingContactBand left right c) := by
  classical
  intro t radius _ _
  let w := δ / (4 * (1 + (L : ℝ)))
  have hw : 0 < w := by dsimp [w]; positivity
  let N := ⌊t/w⌋₊ + 1
  let J := Fin N
  have hN : 0 < N := by dsimp [N]; omega
  let _ : Nonempty J := ⟨⟨0,hN⟩⟩
  let a (j : J) := (j.val : ℝ)*w
  let b (j : J) := ((j.val : ℝ)+1)*w
  have each (j : J) : ∃ (ι : Type) (_ : Fintype ι),
      Nonempty (SeparatedInterfaceChart (closingContactBand left right c) (Icc (a j) (b j)) ι
        (Icc (-radius) radius)) := by
    by_cases active : ∃ v ∈ Icc (a j) (b j), δ < right v - left v
    · obtain ⟨v,hv,hδv⟩ := active
      have gap (s : ℝ) (hs : s ∈ Icc (a j) (b j)) : δ / 2 < right s - left s := by
        have width : b j - a j = w := by dsimp [a,b]; ring
        have hd : dist s v ≤ w := by
          rw [Real.dist_eq,abs_le]
          exact ⟨by linarith only [hs.1,hv.2,width],by linarith only [hs.2,hv.1,width]⟩
        have h1 := (hl.dist_le_mul s v).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
        have h2 := (hu.dist_le_mul s v).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
        rw [Real.dist_eq] at h1 h2
        have hmul : (L : ℝ) * w ≤ δ/4 := by
          have h' : (1 + (L : ℝ))*w = δ/4 := by dsimp [w]; field_simp
          linarith only [h',hw]
        linarith only [(abs_le.mp (h1.trans hmul)).2,(abs_le.mp (h2.trans hmul)).1,hδv]
      let γ (i : Bool) (s : ℝ) := if i then right s else left s
      let Q (σ : Bool → Bool) (p : ℝ × ℝ) : ℝ :=
        if σ false ≠ σ true then 1 + c p.1 else 1
      have lip (i : Bool) : LipschitzWith L (γ i) := by
        cases i
        · exact hl
        · exact hu
      have cont (σ : Bool → Bool) : Continuous (Q σ) := by
        by_cases h : σ false ≠ σ true
        · rw [show Q σ = (fun _ : ℝ × ℝ => (1 : ℝ)) + c ∘ Prod.fst from
            funext fun p => if_pos h]
          exact continuous_const.add (hc.comp continuous_fst)
        · simpa only [Q,if_neg h] using
            (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℝ)))
      have sep (s : ℝ) (hs : s ∈ Icc (a j) (b j)) (i k : Bool) (hne : i ≠ k) :
          δ / 2 ≤ |γ i s - γ k s| := by
        have h := gap s hs
        cases i <;> cases k
        · exact (hne rfl).elim
        · change δ / 2 ≤ |left s - right s|
          rw [abs_of_nonpos (by linarith only [h,hδ] : left s - right s ≤ 0)]
          linarith only [h]
        · change δ / 2 ≤ |right s - left s|
          exact h.le.trans (le_abs_self _)
        · exact (hne rfl).elim
      refine ⟨Bool,inferInstance,⟨⟨γ,Q,L,δ/2,by positivity,lip,cont,sep,?_,?_⟩⟩⟩
      · intro p hp _
        have hpos := gap p.1 (interior_subset hp)
        by_cases inside : left p.1 < p.2 ∧ p.2 < right p.1
        · let σ (i : Bool) := !i
          refine ⟨σ,?_,?_⟩
          · intro k
            cases k
            · exact inside.1.le
            · exact inside.2.le
          · simp [Q,σ,closingContactBand,inside]
        · have outside : p.2 ≤ left p.1 ∨ right p.1 ≤ p.2 := by
            by_contra! h
            exact inside ⟨h.1,h.2⟩
          rw [closingContactBand,if_neg inside]
          rcases outside with h | h
          · refine ⟨fun _ => false,?_,by simp [Q]⟩
            intro k
            cases k
            · exact h
            · exact h.trans (show left p.1 ≤ right p.1 by linarith only [hpos,hδ])
          · refine ⟨fun _ => true,?_,by simp [Q]⟩
            intro k
            cases k
            · exact (by linarith only [hpos,hδ] : left p.1 ≤ right p.1).trans h
            · exact h
      · intro p hp _ hne σ side
        have hpos := gap p.1 (interior_subset hp)
        by_cases inside : left p.1 < p.2 ∧ p.2 < right p.1
        · rw [closingContactBand,if_pos inside]
          by_cases h : σ false ≠ σ true
          · simp [Q,h]
          · simpa only [Q,if_neg h] using le_add_of_nonneg_right (hc0 p.1)
        · have outside : p.2 < left p.1 ∨ right p.1 < p.2 := by
            by_contra! h
            exact inside ⟨lt_of_le_of_ne h.1 (Ne.symm (hne false)),
              lt_of_le_of_ne h.2 (hne true)⟩
          have l := side false
          have r := side true
          have eq : σ false = σ true := by
            rcases outside with h | h
            · have h' : p.2 < right p.1 := by linarith only [h,hpos,hδ]
              cases hl : σ false <;> cases hr : σ true <;>
                simp only [hl,hr,Bool.false_eq_true,if_false,if_true] at l r ⊢
              · exact False.elim ((not_le_of_gt h') r)
              · exact False.elim ((not_le_of_gt h) l)
            · have h' : left p.1 < p.2 := by linarith only [h,hpos,hδ]
              cases hl : σ false <;> cases hr : σ true <;>
                simp only [hl,hr,Bool.false_eq_true,if_false,if_true] at l r ⊢
              · exact False.elim ((not_le_of_gt h') l)
              · exact False.elim ((not_le_of_gt h) r)
          simp [Q,eq,closingContactBand,inside]
    · have trivialRate (p : ℝ × ℝ) (hp : p.1 ∈ interior (Icc (a j) (b j))) :
          closingContactBand left right c p.1 p.2 = 1 := by
        have hf' : right p.1 - left p.1 ≤ δ :=
          le_of_not_gt (fun h => active ⟨p.1,interior_subset hp,h⟩)
        unfold closingContactBand
        rw [zero p.1 hf',add_zero,ite_self]
      exact ⟨Empty,inferInstance,⟨⟨fun i => i.elim,fun _ _ => 1,0,1,one_pos,
        fun i => i.elim,fun _ => continuous_const,fun _ _ i => i.elim,
        fun p hp _ => ⟨fun i => i.elim,fun i => i.elim,(trivialRate p hp).le⟩,
        fun p hp _ _ _ _ => (trivialRate p hp).ge⟩⟩⟩
  choose ι hι chart using each
  exact ⟨J,inferInstance,inferInstance,ι,hι,a,b,equal_mesh_disjoint hw N,
    equal_mesh_covers hw,chart⟩

/-- Opposite jumps are admissible along two Lipschitz boundaries
when the band height goes to zero uniformly as its width goes to zero.
No measure hypothesis is imposed on the contact times. -/
theorem closing_contact_band_path_sandwich {left right height : ℝ → ℝ} {L : ℝ≥0} {M : ℝ}
    (hl : LipschitzWith L left) (hu : LipschitzWith L right) (hh : Continuous height)
    (bounds : ∀ s, 0 ≤ height s ∧ height s ≤ M)
    (vanishes : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s,
      right s - left s ≤ δ → height s ≤ ε) :
    GrowthPathSandwich (closingContactBand left right height) 1 (1 + M) := by
  have hm : 0 ≤ M := (bounds 0).1.trans (bounds 0).2
  have hr := measurable_contact_band hl.continuous hu.continuous hh
  have hb (s x : ℝ) : 1 ≤ closingContactBand left right height s x ∧
      closingContactBand left right height s x ≤ 1 + M := by
    unfold closingContactBand
    split
    · exact ⟨by linarith only [(bounds s).1],by linarith only [(bounds s).2]⟩
    · exact ⟨le_rfl,by linarith only [hm]⟩
  apply path_sandwich_of_uniform_approx hr one_pos hb
  intro ε hε
  obtain ⟨δ,hδ,vanish⟩ := vanishes ε hε
  let c (s : ℝ) := max 0 (height s - ε)
  have hc : Continuous c := continuous_const.max (hh.sub continuous_const)
  have hc0 (s : ℝ) : 0 ≤ c s := le_max_left _ _
  have cle (s : ℝ) : c s ≤ height s :=
    max_le (bounds s).1 (sub_le_self _ hε.le)
  have zero (s : ℝ) (hg : right s - left s ≤ δ) : c s = 0 :=
    max_eq_left (sub_nonpos.mpr (vanish s hg))
  let q := closingContactBand left right c
  have hq := measurable_contact_band hl.continuous hu.continuous hc
  have qb (s x : ℝ) : 1 ≤ q s x ∧ q s x ≤ 1 + M := by
    have h := (cle s).trans (bounds s).2
    unfold q closingContactBand
    split
    · exact ⟨by linarith only [hc0 s],by linarith only [h]⟩
    · exact ⟨le_rfl,by linarith only [hm]⟩
  refine ⟨q,hq,path_sandwich_of_separated_time_slabs hq one_pos qb
    (separated_band_atlas hl hu hc hc0 hδ zero),?_⟩
  intro s x
  unfold q closingContactBand
  split
  · have h := le_max_right (0 : ℝ) (height s - ε)
    change |1 + height s - (1 + c s)| ≤ ε
    rw [abs_of_nonneg (by linarith only [cle s])]
    exact (by change height s - ε ≤ c s at h; linarith only [h])
  · rw [sub_self,abs_zero]
    exact hε.le

theorem closing_contact_band_solution {left right height : ℝ → ℝ} {L : ℝ≥0} {M : ℝ}
    (hl : LipschitzWith L left) (hu : LipschitzWith L right) (hh : Continuous height)
    (bounds : ∀ s, 0 ≤ height s ∧ height s ≤ M)
    (vanishes : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s,
      right s - left s ≤ δ → height s ≤ ε) :
    Conclusion (closingContactBand left right height) := by
  have hr := measurable_contact_band hl.continuous hu.continuous hh
  have hm : 0 ≤ M := (bounds 0).1.trans (bounds 0).2
  have hb (s x : ℝ) : 1 ≤ closingContactBand left right height s x ∧
      closingContactBand left right height s x ≤ 1 + M := by
    unfold closingContactBand
    split
    · exact ⟨by linarith only [(bounds s).1],by linarith only [(bounds s).2]⟩
    · exact ⟨le_rfl,by linarith only [hm]⟩
  exact path_sandwich_solution hr one_pos hb
    (closing_contact_band_path_sandwich hl hu hh bounds vanishes)

/-- The centered band, with jump height equal to its half-width. -/
theorem vanishing_contact_band_solution {f : ℝ → ℝ} {L : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith L f) (bf : ∀ s, 0 ≤ f s ∧ f s ≤ M) :
    Conclusion (vanishingContactBand f) := by
  have hn : LipschitzWith L (fun x => -f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro s u
    simpa only [Real.dist_eq,neg_sub_neg,abs_sub_comm] using hf.dist_le_mul s u
  apply closing_contact_band_solution hn hf hf.continuous bf
  intro ε hε
  exact ⟨ε,hε,fun s hs => by linarith only [hs,(bf s).1]⟩


/-- A closed set of positive length with empty interior, obtained by
covering the rationals by an open set of small measure. -/
private lemma exists_closed_thin_time_set :
    ∃ C : Set ℝ, IsClosed C ∧ interior C = ∅ ∧ 0 < volume C ∧ 0 ∉ C := by
  classical
  let D := range (fun q : ℚ => (q : ℝ))
  have hzero : volume D = 0 := (Set.countable_range _).measure_zero volume
  have half : volume D < ENNReal.ofReal (1/2 : ℝ) := by
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨U,hDU,hU,hsmall⟩ := D.exists_isOpen_lt_of_lt _ half
  let C := Icc (0 : ℝ) 1 \ U
  have hcl : IsClosed C := isClosed_Icc.inter hU.isClosed_compl
  have hinter : interior C = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy,hD⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty
      (interior C) isOpen_interior ⟨x,hx⟩
    exact (interior_subset hy).2 (hDU hD)
  have hpos : 0 < volume C := by
    by_contra! h
    have hZ : volume C = 0 := le_antisymm h bot_le
    have sub : Icc (0 : ℝ) 1 ⊆ C ∪ U := by
      intro x hx
      by_cases h : x ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩
    have H := (measure_mono (μ := volume) sub).trans (measure_union_le C U)
    rw [hZ,zero_add,Real.volume_Icc,sub_zero,ENNReal.ofReal_one] at H
    have hhalf : ENNReal.ofReal (1/2 : ℝ) ≤ 1 := by
      exact ENNReal.ofReal_le_one.mpr (by norm_num)
    exact (not_le_of_gt (hsmall.trans_le hhalf)) H
  have hz : 0 ∉ C := fun h => h.2 (hDU ⟨(0 : ℚ),by norm_num⟩)
  exact ⟨C,hcl,hinter,hpos,hz⟩

/-- There is a nontrivial band with opposite jumps and a contact boundary
of positive measure, for which the critical formula holds. -/
theorem exists_positive_boundary_band_solution :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧
      0 < f 0 ∧ 0 < volume (frontier {s | -f s = f s}) ∧
      Conclusion (vanishingContactBand f) := by
  obtain ⟨C,hC,hint,hvol,hzero⟩ := exists_closed_thin_time_set
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hvol
    exact (lt_irrefl _ hvol)
  let f (s : ℝ) := min 1 (Metric.infDist s C)
  have hl : LipschitzWith 1 f := (Metric.lipschitz_infDist_pt C).const_min 1
  have hb (s : ℝ) : 0 ≤ f s ∧ f s ≤ 1 :=
    ⟨le_min zero_le_one Metric.infDist_nonneg,min_le_left _ _⟩
  have eq : {s | -f s = f s} = C := by
    ext s
    have hh := hC.mem_iff_infDist_zero hne (x := s)
    constructor
    · intro h
      have hf : f s = 0 := by
        change -f s = f s at h
        linarith only [h]
      apply hh.mpr
      dsimp [f] at hf
      rcases le_total (1 : ℝ) (Metric.infDist s C) with h1 | h1
      · rw [min_eq_left h1] at hf
        norm_num at hf
      · rwa [min_eq_right h1] at hf
    · intro hs
      change -f s = f s
      simp [f,hh.mp hs]
  have h0 : 0 < f 0 := by
    apply lt_of_le_of_ne (hb 0).1
    intro h
    apply hzero
    rw [← eq]
    change -f 0 = f 0
    rw [← h,neg_zero]
  refine ⟨f,hl,hb,h0,?_,vanishing_contact_band_solution hl hb⟩
  rw [eq,frontier,hC.closure_eq,hint,sdiff_empty]
  exact hvol


end Lip2105

import CriticalScaling.Interfaces.InterfaceDisplacement

/-! A ramped path can avoid a finite set of moving interfaces with explicit
bounds on its kinetic energy and on the exceptional time set. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal

theorem exists_ramped_path_avoiding_interfaces {ι : Type*} [Fintype ι]
    {A : Growth} {L : ℝ≥0} {M δ w b t E : ℝ}
    {γ : ι → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    (times : Finset ℝ) (ends₀ : 0 ∈ times) (endsₜ : t ∈ times)
    (hA : LipschitzWith L (Function.uncurry A)) (hM : 0 ≤ M)
    (hb : ∀ s y, |A s y| ≤ M) (hδ : 0 < δ) (hw : 0 < w) (ht : 0 ≤ t) :
    ∃ ramp : ℝ → ℝ, ∀ f : Path, energy f t ≤ E →
      ∃ a ∈ Ioo 0 w, ∃ (g : Path) (S : Set ℝ),
        g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧
        (∀ s, g.pos s = f.pos s + ramp s * (δ * A s (f.pos s) + a)) ∧
        MeasurableSet S ∧ S ⊆ Icc 0 t ∧
        (volume S ≤ (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) +
          ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2 * b) * ENNReal.ofReal t) /
            ENNReal.ofReal w) ∧
        (∫ s in (0 : ℝ)..t, (g.velocity s - f.velocity s)^2 / 2) ≤
          2 * (δ * (L : ℝ))^2 * (t + 2 * E) +
            (M + w / δ)^2 * ((times.card : ℝ) * (2 * δ)) ∧
        ∀ s ∈ Icc 0 t, s ∉ S →
          g.pos s = f.pos s + δ * A s (f.pos s) + a ∧
          (∀ u ∈ times, δ < |s - u|) ∧
          ∀ j, b < |g.pos s - γ j s| := by
  obtain ⟨ramp, T, hT, hTsize, hLip, hunit, hz, hrest⟩ :=
    exists_partition_ramp times ⟨0, ends₀⟩ hδ
  refine ⟨ramp, fun f hE => ?_⟩
  let Z : Set ℝ := Icc 0 t
  let Zg : Set ℝ := Z \ T
  let J : ℝ → ℝ := fun s => max 0 (min t s)
  have hj (s : ℝ) : J s ∈ Z :=
    ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hjc : Continuous J :=
    continuous_const.max (continuous_const.min continuous_id)
  have hjs (s : ℝ) (hs : s ∈ Z) : J s = s := by
    unfold J
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hf : ContinuousOn f.pos Z := by
    let F (s : ℝ) := f.pos 0 + ∫ u in (0 : ℝ)..s, f.velocity u
    have hc : ContinuousOn F (uIcc 0 t) := continuousOn_const.add
      ((velocity_integrable f ht).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
    rw [uIcc_of_le ht] at hc
    exact hc.congr fun s hs => f.primitive s hs.1
  let Q : ℝ → ℝ := fun s => f.pos (J s) + δ * A s (f.pos (J s))
  have hQ : Measurable Q := by
    have hc := hf.comp_continuous hjc hj
    exact hc.measurable.add (measurable_const.mul
      (hA.continuous.measurable.comp (measurable_id.prodMk hc.measurable)))
  let ν : Measure ℝ := volume.restrict Zg
  have hZg : MeasurableSet Zg := measurableSet_Icc.diff hT
  have hν : ν univ ≤ ENNReal.ofReal t := by
    rw [show ν = volume.restrict Zg from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← sub_zero t, ← Real.volume_Icc]
    exact measure_mono sdiff_subset
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨a, ha, haSize⟩ := exists_offset_avoiding_interfaces ν hQ hγ (b := b) hw
  let U (s y : ℝ) := A s y + a / δ
  have hUL : LipschitzWith L (Function.uncurry U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((Function.uncurry A) x + a / δ) ((Function.uncurry A) y + a / δ)
      ≤ (L : ℝ) * dist x y
    rw [dist_add_right]
    exact hA.dist_le_mul x y
  have hMb : 0 ≤ M + w / δ := add_nonneg hM (div_nonneg hw.le hδ.le)
  have hUb (s y : ℝ) : |U s y| ≤ M + w / δ := by
    calc
      _ ≤ |A s y| + |a / δ| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg ha.1.le hδ.le)]
        exact add_le_add (hb s y) (div_le_div_of_nonneg_right ha.2.le hδ.le)
  obtain ⟨g, hgpos, hgE⟩ := exists_ramped_path hUL hMb hUb hδ ht hT hLip hunit
    (fun s hs => (hrest s hs).2.1) f hE
  have hg (s : ℝ) : g.pos s = f.pos s + ramp s * (δ * A s (f.pos s) + a) := by
    rw [hgpos]
    dsimp [U]
    have h : δ * (a / δ) = a := by field_simp
    calc
      _ = f.pos s + ramp s * (δ * A s (f.pos s) + δ * (a / δ)) := by ring
      _ = _ := by rw [h]
  let Tub : Set ℝ := {s | ∃ j, |Q s + a - γ j s| ≤ b}
  have hTub : MeasurableSet Tub := by
    rw [show Tub = ⋃ j : ι, {s | |Q s + a - γ j s| ≤ b} by ext s; simp [Tub]]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le ((((hQ.add measurable_const).sub (hγ j))).abs) measurable_const
  let S := (T ∩ Z) ∪ (Tub ∩ Zg)
  have hTreal : (volume (T ∩ Z)).toReal ≤ (times.card : ℝ) * (2 * δ) := by
    have hfin : (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ≠ ⊤ := by finiteness
    have hi : volume (T ∩ Z) ≤ (times.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) :=
      (measure_mono inter_subset_left).trans hTsize
    have h := ENNReal.toReal_mono hfin hi
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)] using h
  refine ⟨a, ha, g, S, by rw [hg, hz 0 ends₀, zero_mul, add_zero],
    by rw [hg, hz t endsₜ, zero_mul, add_zero], hg, (hT.inter measurableSet_Icc).union
      (hTub.inter hZg), union_subset inter_subset_right (inter_subset_right.trans sdiff_subset),
    ?_, hgE.trans ?_, ?_⟩
  · have hA' : volume (Tub ∩ Zg) = ν Tub := (Measure.restrict_apply hTub).symm
    calc
      volume S ≤ volume (T ∩ Z) + volume (Tub ∩ Zg) := measure_union_le _ _
      _ ≤ _ := by
        rw [hA']
        exact add_le_add ((measure_mono inter_subset_left).trans hTsize)
          (haSize.trans (ENNReal.div_le_div_right
            (by gcongr) _))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left hTreal (sq_nonneg _)) _
  · intro s hs hn
    have hnT : s ∉ T := fun h => hn (Or.inl ⟨h, hs⟩)
    have hnTub : s ∉ Tub := fun h => hn (Or.inr ⟨h, ⟨hs, hnT⟩⟩)
    have hpos : g.pos s = Q s + a := by
      rw [hg, (hrest s hnT).1, one_mul]
      simp only [Q, hjs s hs]
      ring
    refine ⟨by rw [hpos]; simp only [Q, hjs s hs], (hrest s hnT).2.2, ?_⟩
    intro j
    rw [hpos]
    exact lt_of_not_ge (fun h => hnTub ⟨j, h⟩)

end Lip2105

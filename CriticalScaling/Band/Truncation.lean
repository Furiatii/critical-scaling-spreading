import CriticalScaling.Band.ClosingBand
import CriticalScaling.Band.LowerBound

/-! Continuous height truncation and charging sampled times to disjoint intervals.
The construction uses small positive widths and does not enumerate components
of the complement of the contact set. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology

noncomputable section

def truncatedBandHeight (f : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  min 1 (max 0 (f s / σ - 1))

def truncatedBandRate (f : ℝ → ℝ) (σ : ℝ) : Growth :=
  closingContactBand (fun s => -f s) f (truncatedBandHeight f σ)

private lemma height_bounds (f : ℝ → ℝ) (σ s : ℝ) :
    0 ≤ truncatedBandHeight f σ s ∧ truncatedBandHeight f σ s ≤ 1 := by
  unfold truncatedBandHeight
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem truncated_band_sandwich {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {σ : ℝ} (hσ : 0 < σ) :
    GrowthPathSandwich (truncatedBandRate f σ) 1 2 := by
  have hneg : LipschitzWith 1 (fun s => -f s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s u
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le_mul s u
  have hc : Continuous (truncatedBandHeight f σ) :=
    continuous_const.min (continuous_const.max ((hf.continuous.div_const σ).sub continuous_const))
  have hp := closing_contact_band_path_sandwich hneg hf hc (height_bounds f σ)
  simpa only [truncatedBandRate, one_add_one_eq_two] using hp (by
    intro ε hε
    refine ⟨2 * σ, by positivity, fun s hs => ?_⟩
    have hn : f s / σ ≤ 1 := (div_le_iff₀ hσ).mpr (by linarith)
    simp only [truncatedBandHeight, max_eq_left (sub_nonpos.mpr hn)]
    exact (min_le_right 1 0).trans hε.le)

theorem truncated_band_measurable {f : ℝ → ℝ} (hf : Continuous f) (σ : ℝ) :
    Measurable (Function.uncurry (truncatedBandRate f σ)) := by
  have hc : Continuous (truncatedBandHeight f σ) :=
    continuous_const.min (continuous_const.max ((hf.div_const σ).sub continuous_const))
  have hfs := hf.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  exact Measurable.ite
    ((measurableSet_lt hfs.neg.measurable measurable_snd).inter
      (measurableSet_lt measurable_snd hfs.measurable))
    (measurable_const.add (hc.comp continuous_fst).measurable) measurable_const

theorem truncated_band_bounds (f : ℝ → ℝ) (σ s y : ℝ) :
    1 ≤ truncatedBandRate f σ s y ∧ truncatedBandRate f σ s y ≤ fixedBandRate f s y := by
  have hb := height_bounds f σ s
  by_cases h : |y| < f s
  · have hy : -f s < y ∧ y < f s := abs_lt.mp h
    simp only [truncatedBandRate, closingContactBand, fixedBandRate, if_pos hy, if_pos h]
    constructor <;> linarith only [hb.1, hb.2]
  · have hn : ¬(-f s < y ∧ y < f s) := fun hy => h (abs_lt.mpr hy)
    simp [truncatedBandRate, closingContactBand, fixedBandRate, hn, h]

theorem truncated_band_agrees {f : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ) {s : ℝ}
    (hs : ¬(0 < f s ∧ f s < 2 * σ)) (y : ℝ) :
    truncatedBandRate f σ s y = fixedBandRate f s y := by
  by_cases h : |y| < f s
  · have h₀ : 0 < f s := (abs_nonneg y).trans_lt h
    have h₂ : 2 * σ ≤ f s := le_of_not_gt fun hf => hs ⟨h₀, hf⟩
    have h₁ : 1 ≤ f s / σ - 1 := by
      have hi := (le_div_iff₀ hσ).mpr h₂
      linarith only [hi]
    simp only [truncatedBandRate, closingContactBand, fixedBandRate, if_pos (abs_lt.mp h),
      if_pos h, truncatedBandHeight, min_eq_left (h₁.trans (le_max_right _ _)), one_add_one_eq_two]
  · have hn : ¬(-f s < y ∧ y < f s) := fun hy => h (abs_lt.mpr hy)
    simp [truncatedBandRate, closingContactBand, fixedBandRate, hn, h]

/-- On a finite window the set of small positive widths can have arbitrarily
small measure, regardless of the measure of the set of zero widths. -/
theorem exists_small_positive_width_times {f : ℝ → ℝ} (hf : Continuous f)
    {T ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, volume (Icc 0 T ∩ {s | 0 < f s ∧ f s < 3 * σ}) < ENNReal.ofReal ε := by
  let σ (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := Icc (0 : ℝ) T ∩ {s | 0 < f s ∧ f s < 3 * σ n}
  have hm (n : ℕ) : MeasurableSet (S n) := by
    exact measurableSet_Icc.inter ((measurableSet_lt measurable_const hf.measurable).inter
      (measurableSet_lt hf.measurable measurable_const))
  have hs : Antitone S := by
    intro i j hij s h
    have hi : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hσ : σ j ≤ σ i := by
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hi])
    exact ⟨h.1, h.2.1, h.2.2.trans_le (mul_le_mul_of_nonneg_left hσ (by norm_num))⟩
  have hempty : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s h
    have hs₀ := ((mem_iInter.mp h) 0).2.1
    obtain ⟨n, hn⟩ := exists_nat_gt (3 / f s)
    have bad := ((mem_iInter.mp h) n).2.2
    have large := (div_lt_iff₀ hs₀).mp hn
    have small : f s * ((n : ℝ) + 1) < 3 := by
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp
      simpa only [σ, ← mul_div_assoc, mul_one] using bad
    nlinarith only [large, small, hs₀]
  have tend := tendsto_measure_iInter_atTop
    (μ := (volume : Measure ℝ)) (fun n => (hm n).nullMeasurableSet) hs
    ⟨0, (measure_mono inter_subset_left |>.trans_lt
      (show volume (Icc (0 : ℝ) T) < ⊤ from measure_Icc_lt_top)).ne⟩
  rw [hempty, measure_empty] at tend
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨σ n, by dsimp [σ]; positivity, hn⟩

/-- Count sampled times by charging one interval of length w to each hit.
The intervals fit in the time window enlarged on the right by w. -/
theorem sampled_times_charge {b w A B : ℝ} (hb : 0 < b) (hw : 0 ≤ w) (hwb : w ≤ b)
    (K : Finset ℕ) (S : Set ℝ) (hwin : ∀ k ∈ K, (k : ℝ) * b ∈ Icc A B)
    (hcharge : ∀ k ∈ K, Ico ((k : ℝ) * b) (k * b + w) ⊆ S) :
    ENNReal.ofReal ((K.card : ℝ) * w) ≤ volume (S ∩ Icc A (B + w)) := by
  let J (k : ℕ) := Ico ((k : ℝ) * b) (k * b + w)
  have ordered {i j : ℕ} (hlt : i < j) : Disjoint (J i) (J j) := by
    refine Set.disjoint_left.mpr fun s hs ht => ?_
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show i + 1 ≤ j by omega)
    have end_le : (i : ℝ) * b + w ≤ (j : ℝ) * b := by
      have hn := mul_le_mul_of_nonneg_right hcast hb.le
      nlinarith only [hn, hwb]
    exact (not_lt_of_ge (end_le.trans ht.1)) hs.2
  have disj : (K : Set ℕ).PairwiseDisjoint J := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered h
    · exact (ordered h).symm
  have subset : (⋃ k ∈ K, J k) ⊆ S ∩ Icc A (B + w) := by
    intro s hs
    simp only [mem_iUnion] at hs
    obtain ⟨k, hk, hks⟩ := hs
    exact ⟨hcharge k hk hks, (hwin k hk).1.trans hks.1,
      hks.2.le.trans (add_le_add_left (hwin k hk).2 _)⟩
  refine le_trans ?_ (measure_mono subset)
  rw [measure_biUnion_finset disj (fun _ _ => measurableSet_Ico)]
  simp only [J, Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw), Finset.sum_const, nsmul_eq_mul]

/-- A mesh hit of sufficiently positive width in the truncation region can be
charged to the slightly enlarged set of small positive widths. -/
theorem sampled_band_times_charge {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {b a σ A B : ℝ} (hb : 0 < b) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : a * b ≤ σ) (K : Finset ℕ)
    (hwin : ∀ k ∈ K, (k : ℝ) * b ∈ Icc A B)
    (hhit : ∀ k ∈ K, a * b < f ((k : ℝ) * b) ∧ f ((k : ℝ) * b) < 2 * σ) :
    ENNReal.ofReal ((K.card : ℝ) * (a * b)) ≤
      volume ({s | 0 < f s ∧ f s < 3 * σ} ∩ Icc A (B + a * b)) := by
  refine sampled_times_charge hb (by positivity) ?_ K _ hwin ?_
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 hb.le
  · intro k hk s hs
    have step := hf.dist_le_mul s ((k : ℝ) * b)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hs.1)] at step
    obtain ⟨lo, hi⟩ := abs_le.mp step
    exact ⟨by linarith only [(hhit k hk).1, hs.2, lo],
      by linarith only [(hhit k hk).2, hs.2, hi, hsmall]⟩


/-- The charge bound on the original window includes one mesh width to pay
for the extra interval on the right. -/
theorem sampled_band_times_count {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {b a σ A B : ℝ} (hb : 0 < b) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : a * b ≤ σ) (K : Finset ℕ)
    (hwin : ∀ k ∈ K, (k : ℝ) * b ∈ Icc A B)
    (hhit : ∀ k ∈ K, a * b < f ((k : ℝ) * b) ∧ f ((k : ℝ) * b) < 2 * σ) :
    (K.card : ℝ) * b ≤
      (volume ({s | 0 < f s ∧ f s < 3 * σ} ∩ Icc A B)).toReal / a + b := by
  let S := {s | 0 < f s ∧ f s < 3 * σ}
  have hcap : volume (S ∩ Icc A B) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (show volume (Icc A B) < ⊤ from measure_Icc_lt_top)).ne
  have w0 : 0 ≤ a * b := mul_nonneg ha.le hb.le
  have hedge : S ∩ Icc A (B + a * b) ⊆ (S ∩ Icc A B) ∪ Ioc B (B + a * b) := by
    intro s hs
    by_cases h : s ≤ B
    · exact Or.inl ⟨hs.1, hs.2.1, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hs.2.2⟩
  have bound := (sampled_band_times_charge hf hb ha ha1 hsmall K hwin hhit).trans
    ((measure_mono hedge).trans (measure_union_le _ _))
  rw [Real.volume_Ioc, add_sub_cancel_left, ← ENNReal.ofReal_toReal hcap,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg w0] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg w0)).mp bound
  apply (mul_le_mul_iff_of_pos_right ha).mp
  rw [add_mul, div_mul_cancel₀ _ ha.ne']
  simpa only [mul_assoc, mul_comm a b] using real

/-- Exact decomposition of the growth error into a mesh-time charge and a thin
spatial strip. When the band is open, the estimate needs only its half-width. -/
theorem fixed_band_le_trunc_add_charges (f : ℝ → ℝ) {σ a b : ℝ} (hσ : 0 < σ)
    (s y : ℝ) :
    fixedBandRate f s y ≤ truncatedBandRate f σ s y +
      (if a * b < f s ∧ f s < 2 * σ then 1 else 0) +
      (if |y| ≤ a * b then 1 else 0) := by
  have lo := (truncated_band_bounds f σ s y).1
  have hi : fixedBandRate f s y ≤ 2 := by
    unfold fixedBandRate
    split <;> norm_num
  by_cases h : a * b < f s ∧ f s < 2 * σ
  · rw [if_pos h]
    split <;> linarith only [lo, hi]
  · rw [if_neg h, add_zero]
    by_cases hy : |y| ≤ a * b
    · rw [if_pos hy]
      linarith only [lo, hi]
    · rw [if_neg hy, add_zero]
      by_cases inside : |y| < f s
      · rw [truncated_band_agrees hσ (fun hw => h ⟨(lt_of_not_ge hy).trans inside, hw.2⟩)]
      · simpa only [fixedBandRate, if_neg inside] using lo

end
end Lip2105

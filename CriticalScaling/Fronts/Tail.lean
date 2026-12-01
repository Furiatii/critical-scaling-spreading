import CriticalScaling.Continuous.UpperBase

/-! A bound on the probability that any particle lies outside a spatial interval.
This supplies the unbounded part of the upper estimate for the rightmost particle. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

theorem occupation_tail_le (r : Growth) (ν : OffspringLaw) {ε d h R : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hr : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 < r s y ∧ r s y ≤ R)
    (hν : ValidOffspring ν d) (K k : ℕ) (a : ℝ) :
    tapeLaw r ν ε d h {ω | ∃ j ∈ population K ω (k + 1), a ≤ |h * (j : ℝ)|} ≤
      (K : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (d * R))) ^ (k + 1) * tail d h (k + 1) a := by
  classical
  let all : ℕ → ℤ → Prop := fun _ _ => True
  let P := tapeLaw r ν ε d h
  let B := ENNReal.ofReal (Real.exp (d * R))
  have hmean (n : ℕ) (i : ℤ) : (∑' m : ℕ, (m : ℝ≥0∞) *
      ν (r (ε * (n : ℝ) * d) (ε * (i : ℝ) * h)) m) ≤ meanAt r ε d h n i := by
    exact le_of_eq (hν.1 _ (hr _ (by positivity) _).1).2
  have hb (n : ℕ) (i : ℤ) : meanAt r ε d h n i ≤ B := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hu := mul_le_mul_of_nonneg_right (hr (ε * (n : ℝ) * d) (by positivity)
      (ε * (i : ℝ) * h)).2 hd.le
    linarith only [hu, Real.add_one_le_exp (d * R)]
  have hsite (j : ℤ) : before r ν ε d h all K k j ≤
      (K : ℝ≥0∞) * (B ^ (k + 1) * conv d h (k + 1) j) := by
    have he := before_lin r ν ε d h all K hmean 0 k j
    simp only [Nat.zero_add] at he
    refine he.trans ?_
    rw [lin_superpose, tsum_eq_single (0 : ℤ)]
    · refine mul_le_mul' ?_ (lin_delta_crude _ B (k + 1) (fun n _ i => hb n i) _ le_rfl j)
      simpa using after_zero r ν ε d h all K (0 : ℤ)
    · intro l hl
      have hz : after r ν ε d h all K 0 l = 0 := by
        have hs := after_zero r ν ε d h all K l
        rw [if_neg hl] at hs
        exact le_zero_iff.mp hs
      rw [hz, zero_mul]
  let events (j : ℤ) : Set Tape := {ω | a ≤ |h * (j : ℝ)| ∧
    (1 : ℝ≥0∞) ≤ cnt j (update K k ω (popK all K ω k))}
  have hcover : {ω | ∃ j ∈ population K ω (k + 1), a ≤ |h * (j : ℝ)|} ⊆
      ⋃ j, events j := by
    rintro ω ⟨j, hj, ha⟩
    refine mem_iUnion.mpr ⟨j, ha, ?_⟩
    rw [popK_eq_population all K k ω trivial (fun _ _ _ hc => absurd trivial hc), ← population]
    unfold cnt
    exact_mod_cast List.count_pos_iff.mpr hj
  have hevent (j : ℤ) : P (events j) ≤
      if a ≤ |h * (j : ℝ)| then before r ν ε d h all K k j else 0 := by
    split_ifs with hj
    · have hm : Measurable (fun ω => cnt j (update K k ω (popK all K ω k))) := by
        simp only [cnt_eq_totalW]
        exact step_measurable all K k _
      have hb := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
      rw [one_mul] at hb
      exact (measure_mono fun _ hω => hω.2).trans hb
    · have he : events j = ∅ := by
        ext ω
        simp only [events, mem_setOf_eq, hj, false_and, mem_empty_iff_false]
      rw [he, measure_empty]
  change P _ ≤ _
  refine (measure_mono hcover).trans ((measure_iUnion_le events).trans ((ENNReal.tsum_le_tsum hevent).trans ?_))
  unfold tail
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  split_ifs
  · exact (hsite j).trans_eq (by ring)
  · simp

/-- Tightness at the critical scale, simultaneously over both unbounded spatial tails. -/
theorem far_front_eventually_vacant (r : Growth) (ν : OffspringLaw) {κ t d h R A η : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (hd : 0 < d) (hh : 0 < h) (hwide : wide d h ≤ 2 * d)
    (hr : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 < r s y ∧ r s y ≤ R)
    (hν : ValidOffspring ν d) (hA : 0 < A) (hgap : κ + t * R < A ^ 2 / (4 * t))
    (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop,
      let ε := κ / Real.log (K : ℝ)
      tapeLaw r ν ε d h {ω | ∃ j ∈ population K ω ⌊t / (ε * d)⌋₊,
        A ≤ |ε * h * (j : ℝ)|} < ENNReal.ofReal η := by
  let gap := A ^ 2 / (4 * t) - (κ + t * R)
  have hsmall := ev_exp_small 2 (z := gap) (sub_pos.mpr hgap) hη
  filter_upwards [(eps_tendsto hκ).eventually hsmall,
    (eps_tendsto hκ).eventually (ev_le (div_pos ht hd)), eventually_ge_atTop 2] with K hs he hK
  dsimp only
  set ε : ℝ := κ / Real.log (K : ℝ) with hεdef
  set n : ℕ := ⌊t / (ε * d)⌋₊ with hndef
  have hε : 0 < ε := he.1
  have hεd : 0 < ε * d := mul_pos hε hd
  have hn : 1 ≤ n := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hεd, one_mul]
    exact (le_div_iff₀ hd).mp he.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hphysical (j : ℤ) : A ≤ |ε * h * (j : ℝ)| ↔ A / ε ≤ |h * (j : ℝ)| := by
    rw [div_le_iff₀ hε, show ε * h * (j : ℝ) = (h * (j : ℝ)) * ε by ring,
      abs_mul, abs_of_pos hε]
  simp_rw [hphysical]
  refine ((by simpa only [hk] using occupation_tail_le r ν hε hd hr hν K k (A / ε) :
    tapeLaw r ν ε d h {ω | ∃ j ∈ population K ω n, A / ε ≤ |h * (j : ℝ)|} ≤
      (K : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (d * R))) ^ n * tail d h n (A / ε))).trans_lt ?_
  have hR : 0 ≤ R := (hr 0 le_rfl 0).1.le.trans (hr 0 le_rfl 0).2
  have hnle : (n : ℝ) ≤ t / (ε * d) := Nat.floor_le (by positivity)
  have hgrowth : ENNReal.ofReal (Real.exp (d * R)) ^ n ≤
      ENNReal.ofReal (Real.exp (t * R / ε)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    calc
      _ ≤ (t / (ε * d)) * (d * R) := mul_le_mul_of_nonneg_right hnle (mul_nonneg hd.le hR)
      _ = _ := by field_simp
  have hscale : (n : ℝ) * wide d h ≤ 2 * t / ε := by
    calc
      _ ≤ (n : ℝ) * (2 * d) := mul_le_mul_of_nonneg_left hwide (by positivity)
      _ ≤ (t / (ε * d)) * (2 * d) := mul_le_mul_of_nonneg_right hnle (by positivity)
      _ = _ := by field_simp
  have hgauss : tail d h n (A / ε) ≤ ENNReal.ofReal
      (2 * Real.exp (-(A ^ 2 / (4 * t) / ε))) := by
    refine (tail_le hh hd hn (div_nonneg hA.le hε.le)).trans ?_
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) zero_le_two)
    rw [neg_le_neg_iff]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0)
    have hwpos : 0 < wide d h := by unfold wide; positivity
    rw [show A ^ 2 / (4 * t) / ε = (A / ε) ^ 2 / (2 * (2 * t / ε)) by field_simp <;> ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hscale])
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hcapacity : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (κ / ε)) := by
    have hlog : κ / ε = Real.log (K : ℝ) := by rw [hεdef]; field_simp
    rw [hlog, Real.exp_log hKpos, ENNReal.ofReal_natCast]
  refine (mul_le_mul' (mul_le_mul' hcapacity.le hgrowth) hgauss).trans_lt ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff hη).mpr
  have heq : Real.exp (κ / ε) * Real.exp (t * R / ε) *
      (2 * Real.exp (-(A ^ 2 / (4 * t) / ε))) = 2 * Real.exp (-(gap / ε)) := by
    rw [mul_comm 2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    dsimp [gap]
    rw [show κ / ε + t * R / ε + -(A ^ 2 / (4 * t) / ε) =
      -((A ^ 2 / (4 * t) - (κ + t * R)) / ε) by ring]
    ring
  rwa [heq]

end

end Lip2105

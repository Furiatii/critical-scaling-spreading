import CriticalScaling.Continuous.UpperBase
import CriticalScaling.Continuous.Concentrate

/-! The upper bound with the particle rate separated from a continuous rate above it. The
deterministic step is left as a hypothesis. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section TwoRates

variable (ρp r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ) (A : ℕ → ℤ → Prop)
  [∀ k, DecidablePred (A k)] (K : ℕ)

lemma before_le_two
    (hmean : ∀ (k : ℕ) (i : ℤ), (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (ρp (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ meanAt r ε dt dx k i)
    (k : ℕ) (j : ℤ) :
    before ρp ν ε dt dx A K k j
      ≤ ∑' i : ℤ, min (K : ℝ≥0∞) (after ρp ν ε dt dx A K k i * meanAt r ε dt dx k i)
          * mass dt dx (j - i) := by
  have h := erased_step ρp ν ε dt dx A K k (fun i => if i = j then 1 else 0)
    (meanAt r ε dt dx k) (hmean k)
  have e : ∀ i : ℤ, (∫⁻ y, (if i + y = j then (1 : ℝ≥0∞) else 0) ∂migrationLaw dt dx)
      = mass dt dx (j - i) := by
    intro i
    rw [lintegral_migration, tsum_eq_single (j - i)]
    · simp
    · intro y hy
      have : i + y ≠ j := fun hc => hy (by omega)
      simp [this]
  simp only [e] at h
  unfold before after
  simpa only [cnt_eq_totalW] using h

/-- Linear domination between two generations. -/
lemma before_lin_two
    (hmean : ∀ (k : ℕ) (i : ℤ), (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (ρp (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ meanAt r ε dt dx k i)
    (k0 n : ℕ) (j : ℤ) :
    before ρp ν ε dt dx A K (k0 + n) j
      ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
          (after ρp ν ε dt dx A K k0) (n + 1) j := by
  have step : ∀ n : ℕ, (∀ i, after ρp ν ε dt dx A K (k0 + n) i
        ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
            (after ρp ν ε dt dx A K k0) n i) →
      ∀ j, before ρp ν ε dt dx A K (k0 + n) j
        ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
            (after ρp ν ε dt dx A K k0) (n + 1) j := by
    intro n h j
    refine le_trans (before_le_two ρp r ν ε dt dx A K hmean _ j) ?_
    simp only [lin]
    refine ENNReal.tsum_le_tsum fun i => mul_le_mul_left ?_ _
    exact le_trans (min_le_right _ _) (mul_le_mul_left (h i) _)
  have all : ∀ n : ℕ, ∀ i, after ρp ν ε dt dx A K (k0 + n) i
      ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
          (after ρp ν ε dt dx A K k0) n i := by
    intro n
    induction n with
    | zero => intro i; simp [lin]
    | succ n ih =>
        intro i
        exact le_trans (after_le_before ρp ν ε dt dx A K (k0 + n) i) (step n ih i)
  exact step n (all n) j

end TwoRates

open Classical in
set_option maxHeartbeats 0 in
theorem upper_core_with_region (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 c2 : ℝ)
    (region : Set ℝ)
    (c02' : c0 < c2) (r0 R : ℝ) (r00 : 0 < r0) (r0R' : r0 ≤ R) (ℓ : ℝ) (ℓ0 : 0 < ℓ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ r : Growth, Measurable (Function.uncurry r) →
      ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) →
      (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ r s y ∧ r s y ≤ R) →
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ρp : Growth, (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ ρp s y ∧ ρp s y ≤ r s y) →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      (∀ f : Path, (f.pos 0 = x ∨ f.pos 0 ∈ region) → f.pos t = 0 → energy f t ≤ 2 * (κ + t * R) →
        ∀ e : ℝ, e < κ / 8 → e < min (dt * r0 ^ 2 / 64) (1 / 4) * ℓ / 2 → e < (c2 - c0) / 2 →
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t f b - cost r t f a
          ≤ κ + e - min (dt * r0 ^ 2 / 64) (1 / 4) * (b - a)) →
        (∀ s ∈ Icc (0 : ℝ) t, cost r t f s ≤ c0 + e) → False) →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw ρp ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η ∧
        (κ + 1 ≤ c0 →
          let ε := κ / Real.log (K : ℝ)
          tapeLaw ρp ν ε dt dx
            {ω | ∃ j ∈ population K ω ⌊t / (ε * dt)⌋₊,
              ε * dx * (j : ℝ) ∈ region} < ENNReal.ofReal η) := by
  have r0R : r0 ≤ R := r0R'
  have R0 : 0 < R := lt_of_lt_of_le r00 r0R
  -- the spatial box, chosen independently of the mesh
  set A : ℝ := Real.sqrt (4 * t * (κ + t * (R + 1) + 1)) + |x| + 1 with hAdef
  set A1 : ℝ := A + 1 with hA1def
  have xA : |x| + 1 ≤ A := by
    have := Real.sqrt_nonneg (4 * t * (κ + t * (R + 1) + 1))
    rw [hAdef]; linarith
  have A0 : 0 < A := by linarith [abs_nonneg x]
  have Asq : 4 * t * (κ + t * (R + 1) + 1) ≤ A ^ 2 := by
    have nn : 0 ≤ 4 * t * (κ + t * (R + 1) + 1) := by
      have : 0 ≤ t * (R + 1) := mul_nonneg ht.le (by linarith)
      have : 0 ≤ κ + t * (R + 1) + 1 := by linarith
      positivity
    have s := Real.sq_sqrt nn
    have le : Real.sqrt (4 * t * (κ + t * (R + 1) + 1)) ≤ A := by
      rw [hAdef]; linarith [abs_nonneg x]
    nlinarith only [s, le, Real.sqrt_nonneg (4 * t * (κ + t * (R + 1) + 1))]
  set E : ℝ := 2 * (κ + t * R) with hEdef
  have E0 : 0 ≤ E := by
    have := mul_nonneg ht.le R0.le
    rw [hEdef]; linarith
  set m0 : ℝ := min (min (ℓ * r0 ^ 2 / 200) (ℓ / 16)) (min (κ / 16) ((c2 - c0) / 4)) with hm0
  have m00 : 0 < m0 :=
    lt_min (lt_min (div_pos (mul_pos ℓ0 (pow_pos r00 2)) (by norm_num)) (by linarith))
      (lt_min (by linarith) (by linarith))
  set δ : ℝ := min (min (1 / 2) (1 / (R + 1))) (m0 / (E + 1)) with hδdef
  have δ0 : 0 < δ :=
    lt_min (lt_min (by norm_num) (div_pos one_pos (by linarith)))
      (div_pos m00 (by linarith))
  refine ⟨δ, δ0, fun r hr hcont hbounds d h d0 dδ h0 hδd ρp hρp ν hν hbad => ?_⟩
  have rnn : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 ≤ r s y ∧ r s y ≤ R := fun s hs y =>
    ⟨le_trans r00.le (hbounds s hs y).1, (hbounds s hs y).2⟩
  have δhalf : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have dR : d ≤ 1 / (R + 1) :=
    le_trans dδ.le (le_trans (min_le_left _ _) (min_le_right _ _))
  have d1 : d ≤ 1 := le_trans dδ.le (le_trans δhalf (by norm_num))
  -- facts about every generation
  have rate_bounds : ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ) (i : ℤ),
      r0 ≤ r (ε * (k : ℝ) * d) (ε * (i : ℝ) * h) ∧
        r (ε * (k : ℝ) * d) (ε * (i : ℝ) * h) ≤ R := by
    intro ε ε0 k i
    exact hbounds _ (by positivity) _
  have mean : ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ) (i : ℤ), (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (ρp (ε * (k : ℝ) * d) (ε * (i : ℝ) * h)) n) ≤ meanAt r ε d h k i := by
    intro ε ε0 k i
    have pb := hρp (ε * (k : ℝ) * d) (by positivity) (ε * (i : ℝ) * h)
    have pos := lt_of_lt_of_le r00 pb.1
    rw [(hν.1 _ pos).2]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right pb.2 d0.le
    linarith
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (d * (R + 1))) with hBdef
  have mean_le : ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ) (i : ℤ), meanAt r ε d h k i ≤ B := by
    intro ε ε0 k i
    refine ENNReal.ofReal_le_ofReal ?_
    have u := (rate_bounds ε ε0 k i).2
    have := Real.add_one_le_exp (d * (R + 1))
    have := mul_le_mul_of_nonneg_right u d0.le
    nlinarith only [d0, Real.add_one_le_exp (d * (R + 1)), mul_le_mul_of_nonneg_right u d0.le]
  have target : ∀ (K : ℕ), 2 ≤ K →
      (0 : ℝ) < K ∧ 0 < κ / Real.log K ∧
        (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (κ / (κ / Real.log K))) := by
    intro K hK
    have K1 : (1 : ℝ) < K := by exact_mod_cast hK
    have Kpos : (0 : ℝ) < K := lt_trans one_pos K1
    have lg : 0 < Real.log K := Real.log_pos K1
    refine ⟨Kpos, div_pos hκ lg, ?_⟩
    have : κ / (κ / Real.log K) = Real.log K := by
      field_simp
    rw [this, Real.exp_log Kpos, ENNReal.ofReal_natCast]
  rcases lt_or_ge c0 0 with cneg | cpos
  · -- negative thresholds: the cap alone is enough
    have small := ev_exp_small 1 (z := -c0) (by linarith) hη
    have big : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ t / d := ev_le (div_pos ht d0)
    filter_upwards [(eps_tendsto hκ).eventually small, (eps_tendsto hκ).eventually big,
      eventually_ge_atTop 2] with K hs hb hK
    obtain ⟨Kpos, ε0, _⟩ := target K hK
    set ε := κ / Real.log K with hε
    set P := tapeLaw ρp ν ε d h with hP
    set n := ⌊t / (ε * d)⌋₊ with hn
    set i := ⌊x / (ε * h)⌋ with hi
    have n1 : 1 ≤ n := by
      apply Nat.le_floor
      rw [Nat.cast_one, le_div_iff₀ (mul_pos ε0 d0), one_mul]
      exact (le_div_iff₀ d0).mp hb.2
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set All : ℕ → ℤ → Prop := fun _ _ => True with hAll
    have same : ∀ ω, popK All K ω n = population K ω n := fun ω =>
      popK_eq_population All K n ω trivial (fun _ _ _ hf => absurd trivial hf)
    have expect : after ρp ν ε d h All K n i ≤ (K : ℝ≥0∞) := by
      rw [hm]
      refine le_trans (after_le_before ρp ν ε d h All K m i) ?_
      refine le_trans (before_le_two ρp r ν ε d h All K (mean ε ε0) m i) ?_
      refine le_trans (ENNReal.tsum_le_tsum fun l =>
        mul_le_mul_left (min_le_left _ _) _) ?_
      rw [ENNReal.tsum_mul_left]
      have : (∑' l, mass d h (i - l)) = 1 := by
        rw [← tsum_mass d h]
        exact (Equiv.subLeft i).tsum_eq (mass d h)
      rw [this, mul_one]
    set thr := ENNReal.ofReal ((K : ℝ) * Real.exp (-(c0 / ε))) with hthr
    have sub : {ω | logDensity κ d h t x K ω < (c0 : EReal)}
        ⊆ {ω | thr ≤ cnt i (popK All K ω n)} := by
      intro ω hω
      show thr ≤ cnt i (popK All K ω n)
      rw [same]
      exact low_density Kpos ε0 hω
    have markov : thr * P {ω | thr ≤ cnt i (popK All K ω n)} ≤ (K : ℝ≥0∞) :=
      le_trans (mul_meas_ge_le_lintegral₀
        (popK_fun_measurable All K n (cnt i)).aemeasurable _) expect
    have le : P {ω | logDensity κ d h t x K ω < (c0 : EReal)}
        ≤ ENNReal.ofReal (Real.exp (-(-c0 / ε))) := by
      have t0 : thr ≠ 0 := by
        rw [hthr, Ne, ENNReal.ofReal_eq_zero, not_le]; exact mul_pos Kpos (Real.exp_pos _)
      have ttop : thr ≠ ∞ := ENNReal.ofReal_ne_top
      have rhs : (K : ℝ≥0∞) = thr * ENNReal.ofReal (Real.exp (-(-c0 / ε))) := by
        rw [hthr, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        have : -(c0 / ε) + -(-c0 / ε) = 0 := by ring
        rw [this, Real.exp_zero, mul_one, ENNReal.ofReal_natCast]
      refine le_trans (measure_mono sub) ?_
      exact (ENNReal.mul_le_mul_iff_right t0 ttop).mp (le_trans markov rhs.le)
    refine ⟨lt_of_le_of_lt le ?_, fun hlarge => by linarith⟩
    rw [ENNReal.ofReal_lt_ofReal_iff hη]
    simpa using hs
  -- the main case
  set α : ℝ := d / wide d h with hαdef
  have Wpos : 0 < wide d h := by unfold wide; positivity
  have α0 : 0 < α := div_pos d0 Wpos
  have α1 : α ≤ 1 := by
    rw [hαdef, div_le_one Wpos]; unfold wide; nlinarith only [sq_nonneg h]
  have hsmall : h ≤ δ * d := hδd.le
  have h2 : h ^ 2 ≤ δ ^ 2 * d ^ 2 := by
    have := pow_le_pow_left₀ h0.le hsmall 2
    rwa [mul_pow] at this
  have αhalf : 1 / 2 ≤ α := by
    rw [hαdef, le_div_iff₀ Wpos]
    unfold wide
    have : δ ^ 2 ≤ 1 / 4 := by nlinarith only [δ0, δhalf]
    have : h ^ 2 ≤ d / 4 := by
      have a1 : d ^ 2 ≤ d := by nlinarith only [d0, d1]
      nlinarith only [h2, this, a1, sq_nonneg d]
    linarith
  have gap : 1 - α ≤ 5 / 4 * (δ ^ 2 * d) := by
    have e : 1 - α = (5 * h ^ 2 / 4) / wide d h := by
      rw [hαdef]; unfold wide; field_simp; ring
    rw [e, div_le_iff₀ Wpos]
    have w : d ≤ wide d h := by unfold wide; nlinarith only [sq_nonneg h]
    have p : 0 ≤ 5 / 4 * (δ ^ 2 * d) := by positivity
    have := mul_le_mul_of_nonneg_left w p
    nlinarith only [this, h2]
  have δE : δ ^ 2 * E < m0 := by
    have a1 : δ ^ 2 ≤ δ := by nlinarith only [δ0, δhalf]
    have a2 : δ * (E + 1) ≤ m0 := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have a3 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ E + 1 by linarith)
    have a4 : 0 < δ ^ 2 := pow_pos δ0 2
    nlinarith only [a2, a3, a4]
  set e : ℝ := (1 - α) * E with hedef
  have esmall : e < 5 / 4 * d * m0 := by
    have a1 := mul_le_mul_of_nonneg_right gap E0
    have a2 := mul_lt_mul_of_pos_left δE (show (0 : ℝ) < 5 / 4 * d by linarith)
    rw [hedef]; nlinarith only [a1, a2]
  have e5 : e < 5 / 4 * m0 := by
    have := mul_le_mul_of_nonneg_right d1 m00.le
    nlinarith only [esmall, this]
  have eκ : e < κ / 8 := by
    have : m0 ≤ κ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have ec : e < (c2 - c0) / 2 := by
    have : m0 ≤ (c2 - c0) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  set z0 : ℝ := min (d * r0 ^ 2 / 64) (1 / 4) with hz0def
  have z00 : 0 < z0 :=
    lt_min (div_pos (mul_pos d0 (pow_pos r00 2)) (by norm_num)) (by norm_num)
  have z014 : z0 ≤ 1 / 4 := min_le_right _ _
  have ez : e < z0 * ℓ / 2 := by
    have m1 : m0 ≤ ℓ * r0 ^ 2 / 200 := le_trans (min_le_left _ _) (min_le_left _ _)
    have m2 : m0 ≤ ℓ / 16 := le_trans (min_le_left _ _) (min_le_right _ _)
    rcases le_total (d * r0 ^ 2 / 64) (1 / 4) with k | k
    · rw [hz0def, min_eq_left k]
      have a1 := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 5 / 4 * d by linarith)
      have a2 : 0 ≤ d * r0 ^ 2 * ℓ := mul_nonneg (mul_nonneg d0.le (sq_nonneg _)) ℓ0.le
      nlinarith only [esmall, a1, a2]
    · rw [hz0def, min_eq_right k]
      linarith
  set Bx : ℝ := 2 * A1 + 2 * |x| + 4 with hBx
  -- uniform continuity on the box
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ > 0, ∀ s ∈ Icc (0 : ℝ) t, ∀ s' ∈ Icc (0 : ℝ) t,
      ∀ y y' : ℝ, |y| ≤ Bx → |y'| ≤ Bx → |s - s'| ≤ θ → |y - y'| ≤ θ →
        |r s y - r s' y'| ≤ z0 := by
    have compact : IsCompact (Icc (0 : ℝ) t ×ˢ Icc (-Bx) Bx) :=
      isCompact_Icc.prod isCompact_Icc
    have uc := compact.uniformContinuousOn_of_continuous
      (hcont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    obtain ⟨θ, θ0, hθ⟩ := Metric.uniformContinuousOn_iff_le.mp uc z0 z00
    refine ⟨θ, θ0, fun s hs s' hs' y y' hy hy' hss hyy => ?_⟩
    have := hθ (s, y) ⟨hs, abs_le.mp hy⟩ (s', y') ⟨hs', abs_le.mp hy'⟩ (by
      rw [Prod.dist_eq]
      exact max_le (by simpa [Real.dist_eq] using hss) (by simpa [Real.dist_eq] using hyy))
    simpa [Function.uncurry, Real.dist_eq] using this
  set ws : ℝ := min 1 (θ / 2) with hwsdef
  have ws0 : 0 < ws := lt_min one_pos (half_pos θ0)
  have ws1 : ws ≤ 1 := min_le_left _ _
  have wsθ : ws ≤ θ := le_trans (min_le_right _ _) (by linarith)
  have ws2 : ws ≤ θ / 2 := min_le_right _ _
  -- the number of blocks
  obtain ⟨Pn, P1, τθ, τΛ, τs⟩ : ∃ Pn : ℕ, 1 ≤ Pn ∧ t / Pn ≤ θ ∧
      κ + 1 < α * ws ^ 2 / (2 * (t / Pn)) - t / Pn * (R + 1) ∧
      Real.sqrt (4 * (t / Pn) * (κ + 1 + t / Pn * (R + 1))) + |x| * (t / Pn) / t
        ≤ ws / 2 := by
    have τ0 : Tendsto (fun P : ℕ => t / (P : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (tendsto_const_nhds (x := t)).div_atTop tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_ge_atTop 1] with P hP
        have : (0 : ℝ) < P := by exact_mod_cast hP
        exact div_pos ht this
    have e1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ θ := (ev_le θ0).mono fun _ h => h.2
    have e2 : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        κ + 1 < α * ws ^ 2 / (2 * τ) - τ * (R + 1) := by
      have K1 : 0 < α * ws ^ 2 / 2 := by positivity
      have c : 0 < min 1 (α * ws ^ 2 / 2 / (κ + R + 3)) :=
        lt_min one_pos (div_pos K1 (by linarith))
      filter_upwards [ev_le c] with τ ⟨τ0, τc⟩
      have a1 : τ ≤ 1 := le_trans τc (min_le_left _ _)
      have a2 : τ * (κ + R + 3) ≤ α * ws ^ 2 / 2 :=
        (le_div_iff₀ (by linarith)).mp (le_trans τc (min_le_right _ _))
      have a3 : κ + R + 3 ≤ α * ws ^ 2 / (2 * τ) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [a2, τ0]
      have a4 : τ * (R + 1) ≤ R + 1 := by nlinarith only [a1, R0]
      linarith
    have e3 : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        Real.sqrt (4 * τ * (κ + 1 + τ * (R + 1))) + |x| * τ / t ≤ ws / 2 := by
      have cont : Continuous fun τ : ℝ =>
          Real.sqrt (4 * τ * (κ + 1 + τ * (R + 1))) + |x| * τ / t := by
        refine Continuous.add (Real.continuous_sqrt.comp ?_) ?_
        · exact (continuous_const.mul continuous_id).mul
            (continuous_const.add (continuous_id.mul continuous_const))
        · exact (continuous_const.mul continuous_id).div_const _
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp at lim
      exact (lim.eventually (gt_mem_nhds (half_pos ws0))).mono fun _ h => h.le
    obtain ⟨P, hP⟩ := ((τ0.eventually (e1.and (e2.and e3))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨P, hP.2, hP.1.1, hP.1.2.1, hP.1.2.2⟩
  set τ : ℝ := t / Pn with hτdef
  have Pr : (0 : ℝ) < Pn := by exact_mod_cast P1
  have τ0 : 0 < τ := div_pos ht Pr
  have Pτ : (Pn : ℝ) * τ = t := by rw [hτdef]; field_simp
  set C1 : ℝ := 6 * A1 + 2 * |x| + 3 with hC1
  have C10 : 0 < C1 := by
    have : 0 < A1 := by rw [hA1def]; linarith
    rw [hC1]; linarith [abs_nonneg x]
  set ρ : ℝ := min (min (1 / 4) (ws / 8)) (τ ^ 2 * z0 / C1) with hρdef
  have ρ0 : 0 < ρ :=
    lt_min (lt_min (by norm_num) (by linarith)) (div_pos (mul_pos (pow_pos τ0 2) z00) C10)
  have ρ14 : ρ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ρws : ρ ≤ ws / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have C1ρ : C1 * ρ ≤ τ ^ 2 * z0 := by
    have a : ρ * C1 ≤ τ ^ 2 * z0 := (le_div_iff₀ C10).mp (min_le_right _ _)
    linarith
  set e0 : ℝ := min (τ * z0 / 2) (1 / 2) with he0def
  have e00 : 0 < e0 := lt_min (by positivity) (by norm_num)
  have e0κ : -e0 ≤ κ := by linarith
  set N : ℕ := ⌈A / ρ⌉₊ with hNdef
  have NA : A ≤ N * ρ := (div_le_iff₀ ρ0).mp (Nat.le_ceil _)
  have NA1 : (N : ℝ) * ρ ≤ A1 := by
    have a := Nat.ceil_lt_add_one (div_nonneg A0.le ρ0.le)
    have b := mul_lt_mul_of_pos_right a ρ0
    rw [add_mul, div_mul_cancel₀ _ ρ0.ne', one_mul] at b
    rw [hNdef, hA1def]; linarith
  have cellA : ∀ c ∈ Finset.Icc (-(N : ℤ)) N, |(c : ℝ) * ρ| ≤ A1 := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    have a : |(c : ℝ)| ≤ N := by
      rw [abs_le]; exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
    rw [abs_mul, abs_of_pos ρ0]
    exact le_trans (mul_le_mul_of_nonneg_right a ρ0.le) NA1
  set g : ℝ → ℝ := fun a => Real.log (1 + d * a) / d with hgdef
  set L : ℕ → ℤ → ℤ → ℝ := fun q c c' =>
    α * (max (|(c' : ℝ) * ρ - c * ρ| - ρ) 0) ^ 2 / (2 * τ)
      - τ * (g (r (q * τ) (c * ρ)) + 3 * z0) with hLdef
  set Λ : ℝ := α * ws ^ 2 / (2 * τ) - τ * (R + 1) with hΛdef
  set L' : ℕ → ℤ → ℤ → ℝ := fun q c c' => min (L q c c') Λ with hL'def
  set S : ℕ → Finset ℤ := fun q => (front N κ e0 L' q).1 with hSdef
  set u : ℕ → ℤ → ℝ := fun q => (front N κ e0 L' q).2 with hudef
  have blocktime : ∀ q : ℕ, q ≤ Pn → (q : ℝ) * τ ∈ Icc (0 : ℝ) t := by
    intro q hq
    refine ⟨by positivity, ?_⟩
    rw [← Pτ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) τ0.le
  have gR : ∀ a : ℝ, r0 ≤ a → a ≤ R → 0 ≤ g a ∧ g a ≤ a - d * r0 ^ 2 / 4 ∧ g a ≤ R := by
    intro a a1 a2
    have a0 : 0 ≤ a := le_trans r00.le a1
    have da : d * a ≤ 1 := by
      have : d * (R + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp dR
      nlinarith only [mul_le_mul_of_nonneg_left a2 d0.le, this, d0]
    have gap := growth_gap d0 a0 da
    have sq : r0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ r00.le a1 2
    have nn : 0 ≤ g a := div_nonneg (Real.log_nonneg (by
      have := mul_nonneg d0.le a0; linarith)) d0.le
    have upper : g a ≤ a - d * r0 ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left sq d0.le
      simp only [hgdef]; linarith
    refine ⟨nn, upper, ?_⟩
    have : 0 ≤ d * r0 ^ 2 := by positivity
    linarith
  -- a block of cost at most `κ + 1` moves little
  have short : ∀ q ≤ Pn, ∀ c c' : ℤ, L q c c' ≤ κ + 1 →
      max (|(c' : ℝ) * ρ - c * ρ| - ρ) 0
        ≤ Real.sqrt (4 * τ * (κ + 1 + τ * (R + 1))) := by
    intro q hq c c' hL
    set D := max (|(c' : ℝ) * ρ - c * ρ| - ρ) 0 with hD
    have D0 : 0 ≤ D := le_max_right _ _
    have rb := hbounds _ (blocktime q hq).1 ((c : ℝ) * ρ)
    have gb := (gR _ rb.1 rb.2).2.2
    have h1 : α * D ^ 2 / (2 * τ) ≤ κ + 1 + τ * (R + 1) := by
      have : τ * (g (r (q * τ) (c * ρ)) + 3 * z0) ≤ τ * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) τ0.le
      simp only [hLdef, ← hD] at hL
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : D ^ 2 ≤ 4 * τ * (κ + 1 + τ * (R + 1)) := by
      have := mul_le_mul_of_nonneg_right αhalf (sq_nonneg D)
      nlinarith only [this, h1]
    exact Real.le_sqrt_of_sq_le h2
  -- the continuous problem
  have continuum : ∀ y : ℝ, (y = x ∨ y ∈ region) →
      ∀ c ∈ S Pn, |(c : ℝ) * ρ - y| ≤ 2 * ρ → u Pn c < κ - c0 := by
    intro y hy c hcS hcx
    by_contra hcon
    have hu : κ - c0 ≤ u Pn c := not_lt.mp hcon
    obtain ⟨z, hz, hzS, hstep⟩ := front_back N κ e0 L' e0κ Pn c hcS
    set zc : ℕ → ℝ := fun p => (z p : ℝ) * ρ with hzc
    have z_0 : z 0 = 0 := by
      have := hzS 0 (Nat.zero_le _)
      simpa [front] using this
    have urange : ∀ p ≤ Pn, -e0 ≤ u p (z p) ∧ u p (z p) ≤ κ := fun p hp =>
      front_range N κ e0 L' e0κ p (z p) (hzS p hp)
    have Λbig : κ + e0 < Λ := by
      have : e0 ≤ 1 / 2 := min_le_right _ _
      linarith
    have unclip : ∀ p < Pn, L' p (z p) (z (p + 1)) = L p (z p) (z (p + 1)) ∧
        L p (z p) (z (p + 1)) ≤ κ + 1 := by
      intro p hp
      have s := hstep p hp
      have a := urange p hp.le
      have b := urange (p + 1) hp
      have le : L' p (z p) (z (p + 1)) ≤ κ + e0 := by
        simp only [hudef] at a b
        linarith
      have eq : L' p (z p) (z (p + 1)) = L p (z p) (z (p + 1)) := by
        simp only [hL'def] at le ⊢
        refine min_eq_left (le_of_lt (lt_of_not_ge fun hc' => ?_))
        rw [min_eq_right hc'] at le
        linarith
      refine ⟨eq, ?_⟩
      have : e0 ≤ 1 / 2 := min_le_right _ _
      rw [← eq]; linarith
    have tele : ∀ a b : ℕ, a ≤ b → b ≤ Pn →
        (∑ p ∈ Finset.Ico a b, L p (z p) (z (p + 1))) ≤ u a (z a) - u b (z b) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; simp
      | succ b hab ih =>
          intro hb
          have prev := ih (Nat.le_of_succ_le hb)
          have s := hstep b (Nat.lt_of_succ_le hb)
          rw [(unclip b (Nat.lt_of_succ_le hb)).1] at s
          rw [Finset.sum_Ico_succ_top hab]
          simp only [hudef] at prev ⊢
          linarith
    set Yf : ℕ → ℝ := fun p => zc p + (y - zc Pn) * p / Pn with hYf
    set β : ℕ → ℝ := fun p =>
      α * (Yf (p + 1) - Yf p) ^ 2 / (2 * τ) - τ * r (p * τ) (Yf p) + τ * (2 * z0) with hβ
    have zcA : ∀ p ≤ Pn, |zc p| ≤ A1 := fun p hp =>
      cellA (z p) (front_subset N κ e0 L' p (hzS p hp))
    have zPx : |y - zc Pn| ≤ 2 * ρ := by
      have : zc Pn = (c : ℝ) * ρ := by simp [hzc, hz]
      rw [this, abs_sub_comm]; exact hcx
    have dist : ∀ p ≤ Pn, |Yf p - zc p| ≤ 2 * ρ := by
      intro p hp
      have l0 : (0 : ℝ) ≤ (p : ℝ) / Pn := by positivity
      have l1 : (p : ℝ) / Pn ≤ 1 := (div_le_one Pr).mpr (by exact_mod_cast hp)
      have e' : Yf p - zc p = (y - zc Pn) * ((p : ℝ) / Pn) := by simp only [hYf]; ring
      rw [e', abs_mul, abs_of_nonneg l0]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) l1) zPx
    have Ybox : ∀ p ≤ Pn, |Yf p| ≤ Bx - 1 := by
      intro p hp
      have d' : |Yf p| ≤ |Yf p - zc p| + |zc p| := by
        have := abs_add_le (Yf p - zc p) (zc p)
        simpa using this
      rw [hBx]; linarith [abs_nonneg x, dist p hp, zcA p hp, ρ14]
    have move : ∀ p < Pn, Yf (p + 1) - Yf p = (zc (p + 1) - zc p) + (y - zc Pn) / Pn := by
      intro p _
      simp only [hYf]; push_cast; ring
    have wbound : |(y - zc Pn) / Pn| ≤ 2 * ρ := by
      rw [abs_div, abs_of_pos Pr]
      exact le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast P1)) zPx
    have Δsmall : ∀ p < Pn, |Yf (p + 1) - Yf p| ≤ ws := by
      intro p hp
      have s := short p hp.le (z p) (z (p + 1)) (unclip p hp).2
      have Δz : |zc (p + 1) - zc p|
          ≤ Real.sqrt (4 * τ * (κ + 1 + τ * (R + 1))) + ρ := by
        have : |zc (p + 1) - zc p| - ρ
            ≤ max (|(z (p + 1) : ℝ) * ρ - z p * ρ| - ρ) 0 := le_max_left _ _
        linarith
      have xτ : 0 ≤ |x| * τ / t := div_nonneg (mul_nonneg (abs_nonneg _) τ0.le) ht.le
      rw [move p hp]
      have t1 := abs_add_le (zc (p + 1) - zc p) ((y - zc Pn) / Pn)
      linarith
    have βL : ∀ p < Pn, β p ≤ L p (z p) (z (p + 1)) - τ * z0 := by
      intro p hp
      set Δ := zc (p + 1) - zc p with hΔ
      set D := max (|Δ| - ρ) 0 with hD
      set w := (y - zc Pn) / Pn with hw
      have Δ2A : |Δ| ≤ 2 * A1 := by
        have := abs_sub (zc (p + 1)) (zc p)
        linarith [zcA (p + 1) hp, zcA p hp.le]
      have ΔD : Δ ^ 2 ≤ D ^ 2 + 2 * ρ * |Δ| + ρ ^ 2 := by
        rcases le_total ρ |Δ| with k | k
        · have : D = |Δ| - ρ := max_eq_left (by linarith)
          rw [this, ← sq_abs Δ]; nlinarith only [ρ0, sq_nonneg ρ]
        · have h5 : Δ ^ 2 ≤ ρ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k 2
          have h6 : 0 ≤ 2 * ρ * |Δ| := mul_nonneg (by linarith [ρ0]) (abs_nonneg _)
          linarith only [h5, h6, sq_nonneg D]
      have square : α * (Yf (p + 1) - Yf p) ^ 2 ≤ α * D ^ 2 + 2 * (C1 * ρ) := by
        have e' : Yf (p + 1) - Yf p = Δ + w := move p hp
        have cross : 2 * (Δ * w) ≤ 2 * ((2 * A1) * (2 * ρ)) := by
          have : Δ * w ≤ (2 * A1) * (2 * ρ) := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul]
            exact mul_le_mul Δ2A wbound (abs_nonneg _) (le_trans (abs_nonneg _) Δ2A)
          linarith
        have w2 : w ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) wbound 2
        have aD : α * Δ ^ 2 ≤ α * D ^ 2 + (2 * ρ * |Δ| + ρ ^ 2) := by
          have m := mul_le_mul_of_nonneg_left ΔD α0.le
          have nn : 0 ≤ 2 * ρ * |Δ| + ρ ^ 2 := by
            have : 0 ≤ 2 * ρ * |Δ| := mul_nonneg (by linarith [ρ0]) (abs_nonneg _)
            positivity
          have := mul_le_of_le_one_left nn α1
          nlinarith only [m, this]
        have A10 : 0 ≤ A1 := by rw [hA1def]; linarith only [A0]
        have rest : α * (2 * (Δ * w) + w ^ 2)
            ≤ 2 * ((2 * A1) * (2 * ρ)) + (2 * ρ) ^ 2 := by
          have pos : 0 ≤ 2 * ((2 * A1) * (2 * ρ)) + (2 * ρ) ^ 2 :=
            add_nonneg (mul_nonneg zero_le_two (mul_nonneg
              (mul_nonneg zero_le_two A10) (mul_nonneg zero_le_two ρ0.le))) (sq_nonneg _)
          refine le_trans (mul_le_mul_of_nonneg_left (add_le_add cross w2) α0.le) ?_
          exact mul_le_of_le_one_left pos α1
        have rΔ : 2 * ρ * |Δ| ≤ 2 * ρ * (2 * A1) :=
          mul_le_mul_of_nonneg_left Δ2A (by linarith [ρ0])
        have ρsq : ρ ^ 2 ≤ ρ := by nlinarith only [ρ0, ρ14]
        have sq4 : (2 * ρ) ^ 2 ≤ ρ := by nlinarith only [ρ0, ρ14]
        have total : α * (Δ + w) ^ 2 = α * Δ ^ 2 + α * (2 * (Δ * w) + w ^ 2) := by ring
        rw [e', total, hC1]
        have xnn : 0 ≤ |x| * ρ := mul_nonneg (abs_nonneg _) ρ0.le
        nlinarith only [aD, rest, rΔ, ρsq, sq4, ρ0, xnn]
      have rz := hbounds _ (blocktime p hp.le).1 (zc p)
      have gz := (gR _ rz.1 rz.2).2.1
      have shift : r (p * τ) (zc p) - z0 ≤ r (p * τ) (Yf p) := by
        have zbox : |zc p| ≤ Bx := by
          rw [hBx]
          have A10 : 0 ≤ A1 := by rw [hA1def]; linarith only [A0]
          linarith [zcA p hp.le, abs_nonneg x]
        have ybox : |Yf p| ≤ Bx := by linarith [Ybox p hp.le]
        have near : |zc p - Yf p| ≤ θ := by
          rw [abs_sub_comm]; linarith [dist p hp.le, ρws, wsθ, ws0]
        have a := hθ _ (blocktime p hp.le) _ (blocktime p hp.le) (zc p) (Yf p) zbox ybox
          (by simpa using θ0.le) near
        have := (abs_le.mp a).2
        linarith
      have kin : α * (Yf (p + 1) - Yf p) ^ 2 / (2 * τ)
          ≤ α * D ^ 2 / (2 * τ) + C1 * ρ / τ := by
        have e2 : 2 * (C1 * ρ) / (2 * τ) = C1 * ρ / τ := by field_simp
        have := div_le_div_of_nonneg_right square (by positivity : (0 : ℝ) ≤ 2 * τ)
        rw [add_div, e2] at this
        exact this
      have ratio : C1 * ρ / τ ≤ τ * z0 := by
        rw [div_le_iff₀ τ0]; nlinarith only [C1ρ]
      have z64 : 16 * z0 ≤ d * r0 ^ 2 / 4 := by
        have : z0 ≤ d * r0 ^ 2 / 64 := min_le_left _ _
        linarith
      have Lv : L p (z p) (z (p + 1))
          = α * D ^ 2 / (2 * τ) - τ * (g (r (p * τ) (zc p)) + 3 * z0) := rfl
      have final : g (r (p * τ) (zc p)) - r (p * τ) (Yf p) + 7 * z0 ≤ 0 := by
        linarith
      have scaled := mul_le_mul_of_nonneg_left final τ0.le
      rw [Lv]
      simp only [hβ]
      nlinarith only [kin, ratio, scaled]
    -- the reversed piecewise linear path
    set Yz : ℕ → ℝ := fun q => Yf (Pn - q) with hYz
    set path : Path := pwPath τ Pn Yz with hpath
    have Y0 : Yf 0 = 0 := by
      simp [hYf, hzc, z_0]
    have YP : Yf Pn = y := by
      simp only [hYf]; field_simp; ring
    have start : path.pos 0 = y := by
      have := pw_grid (Y := Yz) (P := Pn) τ0 0 (Nat.zero_le _)
      simp only [Nat.cast_zero, zero_mul] at this
      rw [hpath, this]; simp [hYz, YP]
    have finish : path.pos t = 0 := by
      have := pw_grid (Y := Yz) (P := Pn) τ0 Pn le_rfl
      rw [Pτ] at this
      rw [hpath, this]; simp [hYz, Y0]
    have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R := by
      intro s hs y
      have := hbounds s hs y
      rw [abs_le]; constructor <;> linarith
    have hi : ∀ q : Path, IntervalIntegrable (integrand r t q) volume 0 t :=
      integrand_integrable hr hB ht.le
    set γ : ℕ → ℝ := fun q => β (Pn - 1 - q) / τ with hγ
    set F : ℝ → ℝ := fun s => cost r t path s - (1 - α) * energy path s + z0 * s with hF
    have block : ∀ q < Pn, ∀ a b : ℝ, q * τ ≤ a → a ≤ b → b ≤ (q + 1) * τ →
        F b - F a ≤ γ q * (b - a) := by
      intro q hq a b a1 ab b1
      set p := Pn - 1 - q with hp
      have pP : p < Pn := by omega
      have pq : Pn - q = p + 1 := by omega
      have pq1 : Pn - (q + 1) = p := by omega
      have qt : ((q : ℝ) + 1) * τ ≤ t := by
        have := (blocktime (q + 1) hq).2
        push_cast at this; exact this
      have a0 : 0 ≤ a := le_trans (by positivity) a1
      have bt : b ≤ t := le_trans b1 qt
      have mem_a : a ∈ Icc (0 : ℝ) t := ⟨a0, le_trans ab bt⟩
      have mem_b : b ∈ Icc (0 : ℝ) t := ⟨le_trans a0 ab, bt⟩
      have b0 : 0 ≤ b := le_trans a0 ab
      have iab : IntervalIntegrable (integrand r t path) volume a b := by
        refine (hi path).mono_set ?_
        rw [uIcc_of_le ab, uIcc_of_le ht.le]
        exact Icc_subset_Icc a0 bt
      have isq := sq_integrable path a0 b0
      have iG : IntervalIntegrable (fun s => integrand r t path s
          - (1 - α) * ((path.velocity s) ^ 2 / 2) + z0) volume a b :=
        (iab.sub (isq.const_mul (1 - α))).add intervalIntegrable_const
      have asint : F b - F a = ∫ s in a..b, (integrand r t path s
          - (1 - α) * ((path.velocity s) ^ 2 / 2) + z0) := by
        rw [intervalIntegral.integral_add (iab.sub (isq.const_mul (1 - α)))
          intervalIntegrable_const, intervalIntegral.integral_sub iab (isq.const_mul (1 - α)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          ← energy_sub path a0 b0]
        have c1 : (∫ s in a..b, integrand r t path s)
            = cost r t path b - cost r t path a := by
          rw [← action_eq (hi path) mem_a mem_b]; rfl
        rw [c1]
        simp only [hF]; ring
      rw [asint]
      have point : ∀ᵐ s ∂volume.restrict (Icc a b), integrand r t path s
          - (1 - α) * ((path.velocity s) ^ 2 / 2) + z0 ≤ γ q := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume (((q : ℝ) + 1) * τ))] with s hs hne
        have s1 : q * τ ≤ s := le_trans a1 hs.1
        have s2 : s ≤ (q + 1) * τ := le_trans hs.2 b1
        have s3 : s < (q + 1) * τ := lt_of_le_of_ne s2 hne
        have vel : path.velocity s = (Yf p - Yf (p + 1)) / τ := by
          show slope τ Pn Yz s = _
          rw [slope_block τ0 hq s1 s3]
          simp only [hYz, pq, pq1]
        set l := (s - q * τ) / τ with hl
        have l0 : 0 ≤ l := div_nonneg (by linarith) τ0.le
        have l1 : l ≤ 1 := (div_le_one τ0).mpr (by linarith)
        have pos : path.pos s = Yf (p + 1) + l * (Yf p - Yf (p + 1)) := by
          rw [hpath, pw_block τ0 hq s1 s2]
          simp only [hYz, pq, pq1, ← hl]
        have near : |path.pos s - Yf p| ≤ ws := by
          have e : path.pos s - Yf p = (1 - l) * (Yf (p + 1) - Yf p) := by rw [pos]; ring
          rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l)]
          exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
            (Δsmall p pP)
        have box : |path.pos s| ≤ Bx := by
          have := abs_add_le (path.pos s - Yf p) (Yf p)
          rw [sub_add_cancel] at this
          linarith [Ybox p pP.le]
        have pt : (p : ℝ) * τ = t - (q + 1) * τ := by
          have : (p : ℝ) = Pn - q - 1 := by
            have : p + q + 1 = Pn := by omega
            have c' : (p : ℝ) + q + 1 = Pn := by exact_mod_cast this
            linarith
          rw [this, ← Pτ]; ring
        have ts : t - s ∈ Icc (0 : ℝ) t := ⟨by linarith, by linarith [le_trans a0 hs.1]⟩
        have near_t : |(t - s) - p * τ| ≤ θ := by
          have : (t - s) - p * τ = (q + 1) * τ - s := by rw [pt]; ring
          rw [this, abs_of_nonneg (by linarith)]
          exact le_trans (by linarith) τθ
        have ybox : |Yf p| ≤ Bx := by linarith [Ybox p pP.le]
        have joint := hθ (t - s) ts (p * τ) (blocktime p pP.le) (path.pos s) (Yf p) box ybox
          near_t (le_trans near wsθ)
        have low : r (p * τ) (Yf p) - z0 ≤ r (t - s) (path.pos s) := by
          have a' := (abs_le.mp joint).1
          linarith
        have value : γ q = α * (((Yf p - Yf (p + 1)) / τ) ^ 2 / 2)
            - r (p * τ) (Yf p) + 2 * z0 := by
          simp only [hγ, ← hp, hβ]
          field_simp
          ring
        unfold integrand
        rw [vel, value]
        have split : ((Yf p - Yf (p + 1)) / τ) ^ 2 / 2 - r (t - s) (path.pos s)
            - (1 - α) * (((Yf p - Yf (p + 1)) / τ) ^ 2 / 2) + z0
            = α * (((Yf p - Yf (p + 1)) / τ) ^ 2 / 2) - r (t - s) (path.pos s) + z0 := by ring
        rw [split]
        linarith
      have := intervalIntegral.integral_mono_ae_restrict ab iG
        (intervalIntegrable_const (c := γ q)) point
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have sums : ∀ i j : ℕ, i ≤ j → j ≤ Pn →
        blockSum τ γ i j = ∑ p ∈ Finset.Ico (Pn - j) (Pn - i), β p := by
      intro i j hij hj
      have e : blockSum τ γ i j = ∑ q ∈ Finset.Ico i j, β (Pn - 1 - q) := by
        unfold blockSum
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [hγ]; field_simp
      have bound : j ≤ (Pn - 1) + 1 := by omega
      rw [e, Finset.sum_Ico_reflect β i bound]
      have e1 : Pn - 1 + 1 - j = Pn - j := by omega
      have e2 : Pn - 1 + 1 - i = Pn - i := by omega
      rw [e1, e2]
    have βsum : ∀ a b : ℕ, a ≤ b → b ≤ Pn →
        (∑ p ∈ Finset.Ico a b, β p)
          ≤ (∑ p ∈ Finset.Ico a b, L p (z p) (z (p + 1))) - ((b - a : ℕ) : ℝ) * (τ * z0) := by
      intro a b _ hb
      have : (∑ p ∈ Finset.Ico a b, β p)
          ≤ ∑ p ∈ Finset.Ico a b, (L p (z p) (z (p + 1)) - τ * z0) :=
        Finset.sum_le_sum fun p hp =>
          βL p (lt_of_lt_of_le (Finset.mem_Ico.mp hp).2 hb)
      rwa [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have strict : ∀ i j : ℕ, i ≤ j → j ≤ Pn → blockSum τ γ i j < κ := by
      intro i j hij hj
      rw [sums i j hij hj]
      rcases Nat.eq_or_lt_of_le hij with rfl | lt
      · simpa using hκ
      have ab : Pn - j ≤ Pn - i := by omega
      have bP : Pn - i ≤ Pn := by omega
      have s := βsum _ _ ab bP
      have tl := tele _ _ ab bP
      have r1 := (urange (Pn - j) (by omega)).2
      have r2 := (urange (Pn - i) bP).1
      have count : (1 : ℝ) ≤ ((Pn - i - (Pn - j) : ℕ) : ℝ) := by
        have : 1 ≤ Pn - i - (Pn - j) := by omega
        exact_mod_cast this
      have := mul_le_mul_of_nonneg_right count (mul_nonneg τ0.le z00.le)
      have e0small : e0 < τ * z0 :=
        lt_of_le_of_lt (min_le_left _ _) (by
          have := mul_pos τ0 z00
          linarith)
      linarith
    have prefix' : ∀ j : ℕ, j ≤ Pn → blockSum τ γ 0 j ≤ c0 := by
      intro j hj
      rw [sums 0 j (Nat.zero_le _) hj, Nat.sub_zero]
      have ab : Pn - j ≤ Pn := Nat.sub_le _ _
      have s := βsum _ _ ab le_rfl
      have tl := tele _ _ ab le_rfl
      have r1 := (urange (Pn - j) ab).2
      have end' : u Pn (z Pn) = u Pn c := by rw [hz]
      have : 0 ≤ ((Pn - (Pn - j) : ℕ) : ℝ) * (τ * z0) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg τ0.le z00.le)
      linarith
    -- strict viability and the value
    set pairs := (Finset.range (Pn + 1) ×ˢ Finset.range (Pn + 1)).filter
      (fun p => p.1 ≤ p.2) with hpairs
    have ne : pairs.Nonempty := ⟨(0, 0), by simp [hpairs]⟩
    set Mx := pairs.sup' ne (fun p => blockSum τ γ p.1 p.2) with hMx
    have Mxκ : Mx < κ := by
      rw [hMx, Finset.sup'_lt_iff]
      intro p hp
      simp [hpairs] at hp
      exact strict p.1 p.2 hp.2 (by omega)
    have Mxub : ∀ i j : ℕ, i ≤ j → j ≤ Pn → blockSum τ γ i j ≤ Mx := by
      intro i j hij hj
      have mem : (i, j) ∈ pairs := by
        simp [hpairs]; omega
      exact Finset.le_sup' (fun p => blockSum τ γ p.1 p.2) mem
    have weakF : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → F b - F a < κ := by
      intro a b a0 ab bt
      refine lt_of_le_of_lt (window_le τ0 P1 block Mxub a0 ab ?_) Mxκ
      rw [Pτ]; exact bt
    have boundF : ∀ s ∈ Icc (0 : ℝ) t, F s - F 0 ≤ c0 := fun s hs =>
      prefix_le τ0 P1 block prefix' hs.1 (by rw [Pτ]; exact hs.2)
    have zero : cost r t path 0 = 0 := by simp [cost]
    have F0 : F 0 = 0 := by simp [hF, zero, energy_zero]
    have enE : energy path t ≤ E := by
      have w := weakF 0 t le_rfl ht.le le_rfl
      rw [F0, sub_zero] at w
      have lower : energy path t - R * t ≤ cost r t path t := by
        have i1 := sq_integrable path (a := 0) (b := t) le_rfl ht.le
        have c' : (∫ v in (0 : ℝ)..t, ((path.velocity v) ^ 2 / 2 - R))
            = energy path t - R * t := by
          rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
          rfl
        rw [← c']
        refine intervalIntegral.integral_mono_on ht.le (i1.sub intervalIntegrable_const)
          (hi path) fun v hv => ?_
        have := (rnn (t - v) (by linarith [hv.2]) (path.pos v)).2
        unfold integrand; linarith
      have en0 : 0 ≤ energy path t := by
        have := energy_mono path le_rfl ht.le
        rwa [energy_zero] at this
      have half := mul_le_mul_of_nonneg_right αhalf en0
      have : 0 ≤ z0 * t := mul_nonneg z00.le ht.le
      simp only [hF] at w
      rw [hEdef]
      nlinarith only [w, lower, half, this]
    have excess : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
        (1 - α) * (energy path b - energy path a) ≤ e := by
      intro a b a0 ab bt
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h1 := energy_mono path (le_trans a0 ab) bt
      have h2 := energy_mono path le_rfl a0
      rw [energy_zero] at h2
      linarith
    have weak : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
        cost r t path b - cost r t path a ≤ κ + e - z0 * (b - a) := by
      intro a b a0 ab bt
      have w := weakF a b a0 ab bt
      have x' := excess a b a0 ab bt
      simp only [hF] at w
      nlinarith only [w, x']
    have bounded : ∀ s ∈ Icc (0 : ℝ) t, cost r t path s ≤ c0 + e := by
      intro s hs
      have w := boundF s hs
      rw [F0, sub_zero] at w
      have x' := excess 0 s le_rfl hs.1 hs.2
      rw [energy_zero, sub_zero] at x'
      have : 0 ≤ z0 * s := mul_nonneg z00.le hs.1
      simp only [hF] at w
      linarith
    exact hbad path (by rwa [start]) finish enE e eκ ez ec weak bounded
  -- choose the margin at the target
  set cands : ℤ := ⌊x / ρ⌋ with hcands
  obtain ⟨ζ, ζ0, hζ⟩ : ∃ ζ > 0, ∀ c : ℤ, (c = cands ∨ c = cands - 1) →
      |(c : ℝ) * ρ - x| ≤ 2 * ρ → c ∈ S Pn → u Pn c + 2 * ζ ≤ κ - c0 := by
    set f : ℤ → ℝ := fun c =>
      if c ∈ S Pn ∧ |(c : ℝ) * ρ - x| ≤ 2 * ρ then (κ - c0 - u Pn c) / 2 else 1 with hf
    have fpos : ∀ c, 0 < f c := by
      intro c
      simp only [hf]
      split
      · rename_i k
        have := continuum x (Or.inl rfl) c k.1 k.2
        linarith
      · exact one_pos
    refine ⟨min (f cands) (f (cands - 1)), lt_min (fpos _) (fpos _), fun c hc hx hS => ?_⟩
    have le : min (f cands) (f (cands - 1)) ≤ f c := by
      rcases hc with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have val : f c = (κ - c0 - u Pn c) / 2 := by
      simp only [hf]; rw [if_pos ⟨hS, hx⟩]
    linarith
  -- probabilistic estimates, for small ε
  set Dm : ℝ := 2 * A1 + 1 with hDm
  set C2 : ℝ := d * (R + 1) + Dm ^ 2 * d / (2 * τ ^ 2) with hC2
  set a1 : ℝ := (2 * N + 1) * Real.exp C2 * (2 * τ / d) with ha1
  set b1 : ℝ := (2 * N + 1) * Real.exp C2 * 4 with hb1
  have a10 : 0 ≤ a1 := by rw [ha1]; positivity
  have b10 : 0 ≤ b1 := by rw [hb1]; positivity
  set kt : ℝ → ℕ → ℕ := fun ε q => ⌊(q : ℝ) * τ / (ε * d)⌋₊ with hkt
  set Al : ℝ → ℕ → ℤ → Prop := fun ε k j =>
    ∀ q ≤ Pn, k = kt ε q → ⌊ε * h * j / ρ⌋ ∈ S q with hAl
  -- the one block estimate
  have blockstep : ∀ q < Pn, ∀ z : ℝ, 0 < z → ∀ᶠ K : ℕ in atTop,
      (∀ c ∈ S q, (∑ l ∈ cell (κ / Real.log K * h) ρ c,
          after ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K (kt (κ / Real.log K) q) l)
        ≤ ENNReal.ofReal (Real.exp ((u q c + z / 2) / (κ / Real.log K)))) →
      ∀ c' ∈ Finset.Icc (-(N : ℤ)) N,
        (∑ j ∈ cell (κ / Real.log K * h) ρ c',
          before ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K
            (kt (κ / Real.log K) (q + 1) - 1) j)
        ≤ ENNReal.ofReal (Real.exp ((reach N κ e0 L' q c' + z) / (κ / Real.log K))) := by
    intro q hq z z0'
    have f1 := ev_poly a1 b1 a10 b10 (half_pos z0')
    have f2 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ τ / d := ev_le (div_pos τ0 d0)
    filter_upwards [(eps_tendsto hκ).eventually f1, (eps_tendsto hκ).eventually f2,
      eventually_ge_atTop 2] with K g1 g2 hK
    intro hQ c' hc'
    obtain ⟨Kpos, ε0, _⟩ := target K hK
    set ε := κ / Real.log K with hε
    have εd : 0 < ε * d := mul_pos ε0 d0
    have εdτ : ε * d ≤ τ := (le_div_iff₀ d0).mp g2.2
    have s0 : 0 < ε * h := mul_pos ε0 h0
    set k0 := kt ε q with hk0
    set k1 := kt ε (q + 1) with hk1
    have k0le : (k0 : ℝ) ≤ q * τ / (ε * d) := Nat.floor_le (by positivity)
    have k0gt : q * τ / (ε * d) < k0 + 1 := Nat.lt_floor_add_one _
    have k1le : (k1 : ℝ) ≤ ((q : ℝ) + 1) * τ / (ε * d) := by
      simp only [hk1, hkt, Nat.cast_add, Nat.cast_one]
      exact Nat.floor_le (by positivity)
    have k1gt : ((q : ℝ) + 1) * τ / (ε * d) < k1 + 1 := by
      simp only [hk1, hkt, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have split : ((q : ℝ) + 1) * τ / (ε * d) = q * τ / (ε * d) + τ / (ε * d) := by ring
    have one : 1 ≤ τ / (ε * d) := (one_le_div εd).mpr εdτ
    have k01 : k0 < k1 := by
      have : (k0 : ℝ) < k1 := by linarith
      exact_mod_cast this
    set ℓ := k1 - k0 with hℓ
    have ℓ1 : 1 ≤ ℓ := by omega
    have ℓcast : (ℓ : ℝ) = k1 - k0 := by rw [hℓ, Nat.cast_sub k01.le]
    have ℓup : (ℓ : ℝ) ≤ τ / (ε * d) + 1 := by rw [ℓcast]; linarith
    have last : k1 - 1 = k0 + (ℓ - 1) := by omega
    set m : ℕ → ℤ → ℝ≥0∞ := fun n i => meanAt r ε d h (k0 + n) i with hm
    set f : ℤ → ℝ≥0∞ := after ρp ν ε d h (Al ε) K k0 with hf
    have dom : ∀ j, before ρp ν ε d h (Al ε) K (k1 - 1) j
        ≤ ∑' l, f l * lin d h m (delta l) ℓ j := by
      intro j
      have a := before_lin_two ρp r ν ε d h (Al ε) K (mean ε ε0) k0 (ℓ - 1) j
      rw [← last, Nat.sub_add_cancel ℓ1] at a
      rwa [lin_superpose] at a
    have supp : ∀ l, f l ≠ 0 → ⌊ε * h * l / ρ⌋ ∈ S q := by
      intro l hl
      by_contra hc
      apply hl
      refine after_erased ρp ν ε d h (Al ε) K k0 l fun hA => ?_
      exact hc (hA q hq.le hk0)
    -- the kernel from a site of cell `c` to cell `c'`
    have kernel : ∀ c ∈ S q, ∀ l ∈ cell (ε * h) ρ c,
        (∑ j ∈ cell (ε * h) ρ c', lin d h m (delta l) ℓ j)
          ≤ ENNReal.ofReal ((2 + 2 * ℓ) * Real.exp (-(L' q c c' / ε) + C2)) := by
      intro c hcS l hl
      have cI := front_subset N κ e0 L' q hcS
      have cρ := cellA c cI
      have c'ρ := cellA c' hc'
      have lc := (mem_cell s0).mp hl
      set rc := r (q * τ) (c * ρ) with hrc
      have rcb := hbounds _ (blocktime q hq.le).1 ((c : ℝ) * ρ)
      set M1 := ENNReal.ofReal (1 + d * (rc + 3 * z0)) with hM1
      have inside : ∀ n < ℓ, ∀ i : ℤ,
          ¬ ws / ε ≤ |h * ((i - l : ℤ) : ℝ)| → m n i ≤ M1 := by
        intro n hn i hi
        refine ENNReal.ofReal_le_ofReal ?_
        have near : |ε * (i : ℝ) * h - ε * h * l| ≤ ws := by
          have lt := not_le.mp hi
          rw [lt_div_iff₀ ε0] at lt
          have e : ε * (i : ℝ) * h - ε * h * l = ε * (h * ((i - l : ℤ) : ℝ)) := by
            push_cast; ring
          rw [e, abs_mul, abs_of_pos ε0, mul_comm]
          exact lt.le
        have nc : |ε * (i : ℝ) * h - c * ρ| ≤ ws + ρ := by
          have t1 := abs_add_le (ε * (i : ℝ) * h - ε * h * l) (ε * h * l - c * ρ)
          rw [sub_add_sub_cancel] at t1
          have t2 : |ε * h * (l : ℝ) - c * ρ| ≤ ρ := by
            rw [abs_of_nonneg (by linarith [lc.1])]
            linarith [lc.2]
          linarith
        have box : |ε * (i : ℝ) * h| ≤ Bx := by
          have t1 := abs_add_le (ε * (i : ℝ) * h - c * ρ) (c * ρ)
          rw [sub_add_cancel] at t1
          have : |(c : ℝ) * ρ| ≤ A1 := cρ
          have : 0 < A1 := by rw [hA1def]; linarith
          rw [hBx]; linarith [abs_nonneg x]
        set s := ε * ((k0 + n : ℕ) : ℝ) * d with hs
        have s_eq : s = ε * d * (k0 + n) := by rw [hs]; push_cast; ring
        have klt : (k0 : ℝ) + n + 1 ≤ k1 := by
          have : k0 + n + 1 ≤ k1 := by omega
          exact_mod_cast this
        have sup : s ≤ (q + 1) * τ := by
          have a := le_trans klt k1le
          rw [le_div_iff₀ εd] at a
          nlinarith only [a, s_eq, εd]
        have slo : q * τ - τ ≤ s := by
          have a := k0gt
          rw [div_lt_iff₀ εd] at a
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          nlinarith only [a, s_eq, εd, mul_nonneg this εd.le, εdτ]
        have smem : s ∈ Icc (0 : ℝ) t := by
          refine ⟨by rw [hs]; positivity, le_trans sup ?_⟩
          have := (blocktime (q + 1) hq).2
          push_cast at this; exact this
        have near_t : |s - q * τ| ≤ θ := by
          refine le_trans ?_ τθ
          rw [abs_le]; constructor <;> linarith
        have cbox : |(c : ℝ) * ρ| ≤ Bx := by
          have : 0 < A1 := by rw [hA1def]; linarith
          rw [hBx]; linarith [abs_nonneg x, show |(c : ℝ) * ρ| ≤ A1 from cρ]
        have nθ : |ε * (i : ℝ) * h - c * ρ| ≤ θ := le_trans nc (by linarith)
        have joint := hθ s smem (q * τ) (blocktime q hq.le) _ _ box cbox near_t nθ
        have bound : r s (ε * (i : ℝ) * h) ≤ rc + 3 * z0 := by
          have a := (abs_le.mp joint).2
          linarith
        have := mul_le_mul_of_nonneg_right bound d0.le
        show 1 + r s (ε * (i : ℝ) * h) * d ≤ 1 + d * (rc + 3 * z0)
        linarith
      have M1B : M1 ≤ B := by
        refine ENNReal.ofReal_le_ofReal ?_
        have u1 := rcb.2
        have := Real.add_one_le_exp (d * (R + 1))
        have : d * (rc + 3 * z0) ≤ d * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) d0.le
        linarith
      obtain ⟨H, hH, hmass⟩ := lin_delta_bound m l (ws / ε) M1 B M1B ℓ inside
        (fun n _ i => mean_le ε ε0 _ _) ℓ le_rfl
      set D := max (|(c' : ℝ) * ρ - c * ρ| - ρ) 0 with hD
      have D0 : 0 ≤ D := le_max_right _ _
      have Dle : D ≤ Dm := by
        refine max_le ?_ (by
          have : 0 < A1 := by rw [hA1def]; linarith
          rw [hDm]; linarith)
        have := abs_sub ((c' : ℝ) * ρ) (c * ρ)
        rw [hDm]; linarith [ρ0.le]
      have far : (∑ j ∈ cell (ε * h) ρ c', conv d h ℓ (j - l)) ≤ tail d h ℓ (D / ε) := by
        have each : ∀ j ∈ cell (ε * h) ρ c', conv d h ℓ (j - l)
            = (fun w : ℤ => if D / ε ≤ |h * (w : ℝ)| then conv d h ℓ w else 0) (j - l) := by
          intro j hj
          have jc := (mem_cell s0).mp hj
          have sep : D ≤ |ε * h * (j : ℝ) - ε * h * l| := by
            refine max_le ?_ (abs_nonneg _)
            have t1 : |(c' : ℝ) * ρ - c * ρ|
                ≤ |ε * h * (j : ℝ) - ε * h * l| + ρ := by
              have a := le_abs_self (ε * h * (j : ℝ) - ε * h * l)
              have b := neg_abs_le (ε * h * (j : ℝ) - ε * h * l)
              rcases le_or_gt c' c with k | k
              · have : (c' : ℝ) * ρ ≤ c * ρ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast k) ρ0.le
                rw [abs_of_nonpos (by linarith)]
                linarith [jc.2, lc.1]
              · have : (c : ℝ) * ρ ≤ c' * ρ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) ρ0.le
                rw [abs_of_nonneg (by linarith)]
                linarith [jc.1, lc.2]
            linarith
          have : D / ε ≤ |h * ((j - l : ℤ) : ℝ)| := by
            rw [div_le_iff₀ ε0]
            have e : ε * h * (j : ℝ) - ε * h * l = (h * ((j - l : ℤ) : ℝ)) * ε := by
              push_cast; ring
            rw [e, abs_mul, abs_of_pos ε0] at sep
            exact sep
          simp only [if_pos this]
        rw [Finset.sum_congr rfl each]
        unfold tail
        rw [← tsum_shift (fun w : ℤ => if D / ε ≤ |h * (w : ℝ)| then conv d h ℓ w else 0) l]
        exact ENNReal.sum_le_tsum _
      have ℓW : (ℓ : ℝ) * wide d h ≤ (τ + ε * d) / (ε * α) := by
        have W : wide d h = d / α := by rw [hαdef]; field_simp
        have e : (τ / (ε * d) + 1) * (d / α) = (τ + ε * d) / (ε * α) := by
          field_simp
        rw [W, ← e]
        exact mul_le_mul_of_nonneg_right ℓup (div_nonneg d0.le α0.le)
      have gauss : ∀ (s : ℕ), 1 ≤ s → s ≤ ℓ → ∀ E : ℝ, 0 ≤ E → E ≤ Dm →
          tail d h s (E / ε) ≤ ENNReal.ofReal
            (2 * Real.exp (-(α * E ^ 2 / (2 * τ) / ε) + Dm ^ 2 * d / (2 * τ ^ 2))) := by
        intro s s1 sℓ E E0 ED
        refine le_trans (tail_le h0 d0 s1 (div_nonneg E0 ε0.le))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
        rw [Real.exp_le_exp]
        have sW : (s : ℝ) * wide d h ≤ (τ + ε * d) / (ε * α) :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sℓ) Wpos.le) ℓW
        have sWpos : 0 < (s : ℝ) * wide d h := by
          have : (0 : ℝ) < s := by exact_mod_cast s1
          positivity
        have τε : 0 < τ + ε * d := by linarith
        have step1 : α * E ^ 2 / (2 * ε * (τ + ε * d))
            ≤ (E / ε) ^ 2 / (2 * (s * wide d h)) := by
          have e : α * E ^ 2 / (2 * ε * (τ + ε * d))
              = (E / ε) ^ 2 / (2 * ((τ + ε * d) / (ε * α))) := by
            field_simp
          rw [e]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have step2 : α * E ^ 2 / (2 * τ) / ε - Dm ^ 2 * d / (2 * τ ^ 2)
            ≤ α * E ^ 2 / (2 * ε * (τ + ε * d)) := by
          have inv : 1 / τ - ε * d / τ ^ 2 ≤ 1 / (τ + ε * d) := by
            rw [div_sub_div _ _ τ0.ne' (pow_ne_zero 2 τ0.ne'),
              div_le_div_iff₀ (by positivity) τε]
            have : 0 ≤ τ * (ε * d) ^ 2 := by positivity
            nlinarith only [this]
          have nn : 0 ≤ α * E ^ 2 / (2 * ε) := by
            have := α0.le; positivity
          have m := mul_le_mul_of_nonneg_left inv nn
          have l1 : α * E ^ 2 / (2 * ε) * (1 / τ - ε * d / τ ^ 2)
              = α * E ^ 2 / (2 * τ) / ε - α * E ^ 2 * d / (2 * τ ^ 2) := by
            field_simp
          have l2 : α * E ^ 2 / (2 * ε) * (1 / (τ + ε * d))
              = α * E ^ 2 / (2 * ε * (τ + ε * d)) := by
            field_simp
          have l3 : α * E ^ 2 * d / (2 * τ ^ 2) ≤ Dm ^ 2 * d / (2 * τ ^ 2) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ d0.le) (by positivity)
            have a : α * E ^ 2 ≤ E ^ 2 := mul_le_of_le_one_left (sq_nonneg _) α1
            exact le_trans a (pow_le_pow_left₀ E0 ED 2)
          linarith
        linarith
      have M1pow : M1 ^ ℓ ≤ ENNReal.ofReal
          (Real.exp (τ * (g rc + 3 * z0) / ε + d * (R + 1))) := by
        have rc0 : 0 ≤ rc := le_trans r00.le rcb.1
        have pos : 0 < 1 + d * (rc + 3 * z0) := by
          have : 0 ≤ d * (rc + 3 * z0) := mul_nonneg d0.le (by linarith)
          linarith
        rw [hM1, ← ENNReal.ofReal_pow pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log (pow_pos pos ℓ), Real.exp_le_exp, Real.log_pow]
        have lg : Real.log (1 + d * (rc + 3 * z0)) ≤ d * (g rc + 3 * z0) := by
          have p1 : 0 < 1 + d * rc := by
            have := mul_nonneg d0.le rc0; linarith
          have p2 : 0 < 1 + d * (3 * z0) := by
            have : 0 ≤ d * (3 * z0) := mul_nonneg d0.le (by linarith)
            linarith
          have le : 1 + d * (rc + 3 * z0) ≤ (1 + d * rc) * (1 + d * (3 * z0)) := by
            have : 0 ≤ (d * rc) * (d * (3 * z0)) :=
              mul_nonneg (mul_nonneg d0.le rc0) (mul_nonneg d0.le (by linarith))
            nlinarith only [this]
          have a := Real.log_le_log pos le
          rw [Real.log_mul p1.ne' p2.ne'] at a
          have b := Real.log_le_sub_one_of_pos p2
          have e : d * g rc = Real.log (1 + d * rc) := by
            simp only [hgdef]; field_simp
          have : d * (g rc + 3 * z0) = d * g rc + d * (3 * z0) := by ring
          linarith
        have gb := gR rc rcb.1 rcb.2
        have gz : 0 ≤ g rc + 3 * z0 := by linarith [gb.1]
        have a : (ℓ : ℝ) * Real.log (1 + d * (rc + 3 * z0))
            ≤ (τ / (ε * d) + 1) * (d * (g rc + 3 * z0)) :=
          le_trans (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right ℓup (mul_nonneg d0.le gz))
        have b : (τ / (ε * d) + 1) * (d * (g rc + 3 * z0))
            = τ * (g rc + 3 * z0) / ε + d * (g rc + 3 * z0) := by
          field_simp
        have c'' : d * (g rc + 3 * z0) ≤ d * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [gb.2.2]) d0.le
        linarith
      have main : M1 ^ ℓ * tail d h ℓ (D / ε)
          ≤ ENNReal.ofReal (2 * Real.exp (-(L q c c' / ε) + C2)) := by
        refine le_trans (mul_le_mul' M1pow (gauss ℓ ℓ1 le_rfl D D0 Dle)) ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        have Lv : L q c c' = α * D ^ 2 / (2 * τ) - τ * (g rc + 3 * z0) := rfl
        rw [Lv, hC2]; ring
      have leave : (∑' j, H j)
          ≤ ENNReal.ofReal (2 * ℓ * Real.exp (-(Λ / ε) + C2)) := by
        refine le_trans hmass ?_
        have wsD : ws ≤ Dm := by
          have : 0 < A1 := by rw [hA1def]; linarith
          have : 1 ≤ A1 := by rw [hA1def]; linarith
          rw [hDm]; linarith
        have each : ∀ s ∈ Finset.range ℓ, tail d h s (ws / ε)
            ≤ ENNReal.ofReal (2 * Real.exp (-(α * ws ^ 2 / (2 * τ) / ε)
                + Dm ^ 2 * d / (2 * τ ^ 2))) := by
          intro s hs
          rcases Nat.eq_zero_or_pos s with rfl | sp
          · rw [tail_zero (div_pos ws0 ε0)]; exact zero_le
          · exact gauss s sp (Finset.mem_range.mp hs).le ws ws0.le wsD
        have sum := Finset.sum_le_sum each
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
        have Bpow : B ^ ℓ ≤ ENNReal.ofReal
            (Real.exp (τ * (R + 1) / ε + d * (R + 1))) := by
          rw [hBdef, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have a := mul_le_mul_of_nonneg_right ℓup
            (mul_nonneg d0.le (show 0 ≤ R + 1 by linarith))
          have b : (τ / (ε * d) + 1) * (d * (R + 1))
              = τ * (R + 1) / ε + d * (R + 1) := by field_simp
          linarith
        refine le_trans (mul_le_mul' Bpow sum) (le_of_eq ?_)
        rw [← ENNReal.ofReal_natCast ℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        have ex : Real.exp (τ * (R + 1) / ε + d * (R + 1))
            * Real.exp (-(α * ws ^ 2 / (2 * τ) / ε) + Dm ^ 2 * d / (2 * τ ^ 2))
            = Real.exp (-(Λ / ε) + C2) := by
          rw [← Real.exp_add]
          congr 1
          rw [hΛdef, hC2]; ring
        rw [← ex]; ring
      have total : (∑ j ∈ cell (ε * h) ρ c', lin d h m (delta l) ℓ j)
          ≤ M1 ^ ℓ * tail d h ℓ (D / ε) + ∑' j, H j := by
        refine le_trans (Finset.sum_le_sum fun j _ => hH j) ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_right far _) (ENNReal.sum_le_tsum _)
      refine le_trans total (le_trans (add_le_add main leave) ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have m1 : Real.exp (-(L q c c' / ε) + C2) ≤ Real.exp (-(L' q c c' / ε) + C2) := by
        rw [Real.exp_le_exp]
        have : L' q c c' ≤ L q c c' := min_le_left _ _
        have := div_le_div_of_nonneg_right this ε0.le
        linarith
      have m2 : Real.exp (-(Λ / ε) + C2) ≤ Real.exp (-(L' q c c' / ε) + C2) := by
        rw [Real.exp_le_exp]
        have : L' q c c' ≤ Λ := min_le_right _ _
        have := div_le_div_of_nonneg_right this ε0.le
        linarith
      have a := mul_le_mul_of_nonneg_left m1 (zero_le_two (α := ℝ))
      have b := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ 2 * ℓ by positivity)
      have e : (2 + 2 * (ℓ : ℝ)) * Real.exp (-(L' q c c' / ε) + C2)
          = 2 * Real.exp (-(L' q c c' / ε) + C2)
            + 2 * ℓ * Real.exp (-(L' q c c' / ε) + C2) := by ring
      linarith
    -- assemble the block
    set T : ℤ → ℝ≥0∞ := fun c =>
      ENNReal.ofReal ((2 + 2 * ℓ) * Real.exp (-(L' q c c' / ε) + C2)) with hT
    have gather : (∑ j ∈ cell (ε * h) ρ c', before ρp ν ε d h (Al ε) K (k1 - 1) j)
        ≤ ∑ c ∈ S q, (∑ l ∈ cell (ε * h) ρ c, f l) * T c := by
      refine le_trans (Finset.sum_le_sum fun j _ => dom j) ?_
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      have pt : ∀ l, (∑ j ∈ cell (ε * h) ρ c', f l * lin d h m (delta l) ℓ j)
          ≤ ∑ c ∈ S q, (if l ∈ cell (ε * h) ρ c then f l * T c else 0) := by
        intro l
        rw [← Finset.mul_sum]
        by_cases hl : f l = 0
        · rw [hl, zero_mul]; exact zero_le
        have cS := supp l hl
        have mem : l ∈ cell (ε * h) ρ ⌊ε * h * l / ρ⌋ := mem_cell_floor s0 ρ0 l
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) cS)
        rw [if_pos mem]
        exact mul_le_mul_right (kernel _ cS l mem) _
      refine le_trans (ENNReal.tsum_le_tsum pt) (le_of_eq ?_)
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, tsum_eq_sum (s := cell (ε * h) ρ c)]
      · exact Finset.sum_congr rfl fun l hl => if_pos hl
      · intro l hl; exact if_neg hl
    have each : ∀ c ∈ S q, (∑ l ∈ cell (ε * h) ρ c, f l) * T c
        ≤ ENNReal.ofReal ((2 + 2 * ℓ) * Real.exp C2
            * Real.exp ((reach N κ e0 L' q c' + z / 2) / ε)) := by
      intro c hc
      refine le_trans (mul_le_mul_left (hQ c hc) _) ?_
      rw [hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have le : u q c - L' q c c' ≤ reach N κ e0 L' q c' := by
        unfold reach
        rw [dif_pos ⟨c, hc⟩]
        exact Finset.le_sup' (fun c => (front N κ e0 L' q).2 c - L' q c c') hc
      have ex : Real.exp ((u q c + z / 2) / ε) * Real.exp (-(L' q c c' / ε) + C2)
          ≤ Real.exp C2 * Real.exp ((reach N κ e0 L' q c' + z / 2) / ε) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have := div_le_div_of_nonneg_right le ε0.le
        have e1 : (u q c + z / 2) / ε + -(L' q c c' / ε)
            = (u q c - L' q c c') / ε + z / 2 / ε := by ring
        have e2 : (reach N κ e0 L' q c' + z / 2) / ε
            = reach N κ e0 L' q c' / ε + z / 2 / ε := by ring
        linarith
      have := mul_le_mul_of_nonneg_left ex (show (0 : ℝ) ≤ 2 + 2 * ℓ by positivity)
      nlinarith only [this]
    refine le_trans gather (le_trans (Finset.sum_le_sum each) ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have card : ((S q).card : ℝ) ≤ 2 * N + 1 := by
      have a := Finset.card_le_card (front_subset N κ e0 L' q)
      rw [Int.card_Icc] at a
      have b : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [b] at a
      exact_mod_cast a
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have poly : (2 * (N : ℝ) + 1) * ((2 + 2 * ℓ) * Real.exp C2)
        ≤ Real.exp (z / 2 / ε) := by
      refine le_trans ?_ g1
      have a : (2 + 2 * (ℓ : ℝ)) ≤ 2 * τ / d / ε + 4 := by
        have e : 2 * τ / d / ε = 2 * (τ / (ε * d)) := by field_simp
        linarith
      have e : a1 / ε + b1 = (2 * (N : ℝ) + 1) * ((2 * τ / d / ε + 4) * Real.exp C2) := by
        rw [ha1, hb1]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le) (by positivity)
    have split2 : Real.exp ((reach N κ e0 L' q c' + z) / ε)
        = Real.exp (z / 2 / ε) * Real.exp ((reach N κ e0 L' q c' + z / 2) / ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [split2]
    have nn : (0 : ℝ) ≤ (2 + 2 * ℓ) * Real.exp C2
        * Real.exp ((reach N κ e0 L' q c' + z / 2) / ε) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_right card nn) ?_
    have := mul_le_mul_of_nonneg_right poly
      (Real.exp_pos ((reach N κ e0 L' q c' + z / 2) / ε)).le
    nlinarith only [this]
  -- induction over the blocks
  have masses : ∀ q ≤ Pn, ∀ z : ℝ, 0 < z → ∀ᶠ K : ℕ in atTop,
      ∀ c ∈ S q,
      (∑ l ∈ cell (κ / Real.log K * h) ρ c,
          after ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K (kt (κ / Real.log K) q) l)
        ≤ ENNReal.ofReal (Real.exp ((u q c + z) / (κ / Real.log K))) := by
    intro q
    induction q with
    | zero =>
        intro _ z z0'
        filter_upwards [eventually_ge_atTop 2] with K hK
        intro c hc
        obtain ⟨Kpos, ε0, KE⟩ := target K hK
        set ε := κ / Real.log K with hε
        have c0' : c = 0 := by simpa [hSdef, front] using hc
        have k00 : kt ε 0 = 0 := by simp [hkt]
        rw [k00]
        have le : (∑ l ∈ cell (ε * h) ρ c, after ρp ν ε d h (Al ε) K 0 l)
            ≤ (K : ℝ≥0∞) := by
          refine le_trans (Finset.sum_le_sum fun l _ => after_zero ρp ν ε d h (Al ε) K l) ?_
          rw [Finset.sum_ite_eq']
          split <;> simp
        refine le_trans le ?_
        rw [KE]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have : u 0 c = κ := rfl
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) ε0.le
    | succ q ih =>
        intro hq z z0'
        have qP : q < Pn := Nat.lt_of_succ_le hq
        have f1 := ev_poly (ρ / h) 2 (div_nonneg ρ0.le h0.le) zero_le_two z0'
        have f2 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ τ / d := ev_le (div_pos τ0 d0)
        filter_upwards [ih qP.le (z / 2) (half_pos z0'), blockstep q qP z z0',
          (eps_tendsto hκ).eventually f1, (eps_tendsto hκ).eventually f2,
          eventually_ge_atTop 2] with K hprev hblock g1 g2 hK
        intro c' hc'
        obtain ⟨Kpos, ε0, KE⟩ := target K hK
        set ε := κ / Real.log K with hε
        have εd : 0 < ε * d := mul_pos ε0 d0
        have cI := front_subset N κ e0 L' (q + 1) hc'
        have bound := hblock hprev c' cI
        have k1 : 1 ≤ kt ε (q + 1) := by
          apply Nat.le_floor
          rw [Nat.cast_one, one_le_div εd]
          have a : ε * d ≤ τ := (le_div_iff₀ d0).mp g2.2
          have : τ ≤ ((q + 1 : ℕ) : ℝ) * τ := by
            refine le_mul_of_one_le_left τ0.le ?_
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
          linarith
        have viaReach : (∑ l ∈ cell (ε * h) ρ c',
              after ρp ν ε d h (Al ε) K (kt ε (q + 1)) l)
            ≤ ENNReal.ofReal (Real.exp ((reach N κ e0 L' q c' + z) / ε)) := by
          refine le_trans (Finset.sum_le_sum fun l _ => ?_) bound
          have := after_le_before ρp ν ε d h (Al ε) K (kt ε (q + 1) - 1) l
          rwa [Nat.sub_add_cancel k1] at this
        have viaCap : (∑ l ∈ cell (ε * h) ρ c',
              after ρp ν ε d h (Al ε) K (kt ε (q + 1)) l)
            ≤ ENNReal.ofReal (Real.exp ((κ + z) / ε)) := by
          have each : ∀ l, after ρp ν ε d h (Al ε) K (kt ε (q + 1)) l ≤ (K : ℝ≥0∞) := by
            intro l
            have a := after_le_before ρp ν ε d h (Al ε) K (kt ε (q + 1) - 1) l
            rw [Nat.sub_add_cancel k1] at a
            refine le_trans a (le_trans (before_le_two ρp r ν ε d h (Al ε) K (mean ε ε0) _ l) ?_)
            refine le_trans (ENNReal.tsum_le_tsum fun i =>
              mul_le_mul_left (min_le_left _ _) _) ?_
            rw [ENNReal.tsum_mul_left]
            have : (∑' i, mass d h (l - i)) = 1 := by
              rw [← tsum_mass d h]
              exact (Equiv.subLeft l).tsum_eq (mass d h)
            rw [this, mul_one]
          refine le_trans (Finset.sum_le_sum fun l _ => each l) ?_
          rw [Finset.sum_const, nsmul_eq_mul, KE, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have card := cell_card (mul_pos ε0 h0) ρ0 c'
          have e : ρ / (ε * h) + 1 ≤ ρ / h / ε + 2 := by
            have : ρ / (ε * h) = ρ / h / ε := by field_simp
            linarith
          have : ((cell (ε * h) ρ c').card : ℝ) ≤ Real.exp (z / ε) :=
            le_trans card (le_trans e g1)
          have sp : Real.exp ((κ + z) / ε) = Real.exp (z / ε) * Real.exp (κ / ε) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [sp]
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        have val : u (q + 1) c' = min κ (reach N κ e0 L' q c') := rfl
        rw [val]
        rcases le_total κ (reach N κ e0 L' q c') with k | k
        · rw [min_eq_left k]; exact viaCap
        · rw [min_eq_right k]; exact viaReach
  -- the final union bound
  have all_masses : ∀ᶠ K : ℕ in atTop, ∀ q ∈ Finset.range Pn,
      ∀ c ∈ S q,
      (∑ l ∈ cell (κ / Real.log K * h) ρ c,
          after ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K (kt (κ / Real.log K) q) l)
        ≤ ENNReal.ofReal (Real.exp ((u q c + e0 / 4) / (κ / Real.log K))) := by
    rw [eventually_all_finset]
    intro q hq
    exact masses q (Finset.mem_range.mp hq).le (e0 / 4) (by linarith)
  have all_blocks : ∀ᶠ K : ℕ in atTop, ∀ q ∈ Finset.range Pn,
      (∀ c ∈ S q, (∑ l ∈ cell (κ / Real.log K * h) ρ c,
          after ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K (kt (κ / Real.log K) q) l)
        ≤ ENNReal.ofReal (Real.exp ((u q c + e0 / 2 / 2) / (κ / Real.log K)))) →
      ∀ c' ∈ Finset.Icc (-(N : ℤ)) N,
        (∑ j ∈ cell (κ / Real.log K * h) ρ c',
          before ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K
            (kt (κ / Real.log K) (q + 1) - 1) j)
        ≤ ENNReal.ofReal (Real.exp
            ((reach N κ e0 L' q c' + e0 / 2) / (κ / Real.log K))) := by
    rw [eventually_all_finset]
    intro q hq
    exact blockstep q (Finset.mem_range.mp hq) (e0 / 2) (half_pos e00)
  set Cf : ℝ := Pn * (2 * N + 1) with hCf
  set Cg : ℝ := Pn * 2 with hCg
  have η3 : 0 < η / 3 := by linarith
  have s1 := ev_exp_small Cf (z := e0 / 2) (half_pos e00) η3
  have s2 := ev_exp_small Cg (z := 1) one_pos η3
  have s3 := ev_exp_small 1 ζ0 η3
  have f2 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ τ / d := ev_le (div_pos τ0 d0)
  have f3 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ ρ / (h + 1) :=
    ev_le (div_pos ρ0 (by linarith))
  have f4 := ev_poly (ρ / h) 2 (div_nonneg ρ0.le h0.le) zero_le_two ζ0
  have mz : ∀ᶠ K : ℕ in atTop,
      ∀ c ∈ S Pn,
      (∑ l ∈ cell (κ / Real.log K * h) ρ c,
          after ρp ν (κ / Real.log K) d h (Al (κ / Real.log K)) K (kt (κ / Real.log K) Pn) l)
        ≤ ENNReal.ofReal (Real.exp ((u Pn c + ζ) / (κ / Real.log K))) :=
    masses Pn le_rfl ζ ζ0
  filter_upwards [all_masses, all_blocks, mz, (eps_tendsto hκ).eventually s1,
    (eps_tendsto hκ).eventually s2, (eps_tendsto hκ).eventually s3,
    (eps_tendsto hκ).eventually f2, (eps_tendsto hκ).eventually f3,
    eventually_ge_atTop 2] with K hmass hblocks hfinal g1 g2 g3 g4 g5 hK
  obtain ⟨Kpos, ε0, KE⟩ := target K hK
  set ε := κ / Real.log K with hε
  set Pm := tapeLaw ρp ν ε d h with hPm
  have εd : 0 < ε * d := mul_pos ε0 d0
  have εdτ : ε * d ≤ τ := (le_div_iff₀ d0).mp g4.2
  have s0 : 0 < ε * h := mul_pos ε0 h0
  have εhρ : ε * h < ρ := by
    have a : ε * (h + 1) ≤ ρ := (le_div_iff₀ (by linarith)).mp g5.2
    nlinarith only [a, ε0]
  have kt0 : kt ε 0 = 0 := by simp [hkt]
  have ktpos : ∀ q : ℕ, 1 ≤ q → 1 ≤ kt ε q := by
    intro q hq
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div εd]
    have : τ ≤ (q : ℝ) * τ := le_mul_of_one_le_left τ0.le (by exact_mod_cast hq)
    linarith
  set n := ⌊t / (ε * d)⌋₊ with hn
  set i := ⌊x / (ε * h)⌋ with hi
  have ktP : kt ε Pn = n := by simp only [hkt, hn, Pτ]
  have n1 : 1 ≤ n := ktP ▸ ktpos Pn P1
  have A00 : Al ε 0 0 := by
    intro q hq hk
    rcases Nat.eq_zero_or_pos q with rfl | qp
    · simp [hSdef, front]
    · have := ktpos q qp
      omega
  set thr := ENNReal.ofReal ((K : ℝ) * Real.exp (-(c0 / ε))) with hthr
  set bad : ℕ → Set Tape := fun q =>
    {ω | ∃ j : ℤ, ⌊ε * h * j / ρ⌋ ∉ S q ∧ j ∈ update K (kt ε q - 1) ω
      (popK (Al ε) K ω (kt ε q - 1))} with hbad
  set hit : Set Tape := {ω | thr ≤ cnt i (popK (Al ε) K ω n)} with hhit
  have same_if_no_bad (ω : Tape) (none : ω ∉ ⋃ q ∈ Finset.Icc 1 Pn, bad q) :
      popK (Al ε) K ω n = population K ω n := by
    refine popK_eq_population (Al ε) K n ω A00 fun k _ j hA hj => ?_
    have : ∃ q ≤ Pn, k + 1 = kt ε q ∧ ⌊ε * h * j / ρ⌋ ∉ S q := by
      by_contra hc
      apply hA
      intro q hq hk
      by_contra hS
      exact hc ⟨q, hq, hk, hS⟩
    obtain ⟨q, hq, hk, hS⟩ := this
    have q1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | qp
      · omega
      · exact qp
    apply none
    refine mem_biUnion (Finset.mem_Icc.mpr ⟨q1, hq⟩) ?_
    have e : kt ε q - 1 = k := by omega
    exact ⟨j, hS, by rw [e]; exact hj⟩
  have cover : {ω | logDensity κ d h t x K ω < (c0 : EReal)}
      ⊆ (⋃ q ∈ Finset.Icc 1 Pn, bad q) ∪ hit := by
    intro ω hω
    by_cases hbadω : ω ∈ ⋃ q ∈ Finset.Icc 1 Pn, bad q
    · exact Or.inl hbadω
    · right
      show thr ≤ cnt i (popK (Al ε) K ω n)
      rw [same_if_no_bad ω hbadω]
      exact low_density Kpos ε0 hω
  -- forbidden cells are not visited
  have badq : ∀ q ∈ Finset.Icc 1 Pn, Pm (bad q)
      ≤ ENNReal.ofReal ((2 * N + 1) * Real.exp (-(e0 / 2 / ε)))
        + ENNReal.ofReal (2 * Real.exp (-(1 / ε))) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have pP : p < Pn := by omega
    set k := kt ε (p + 1) - 1 with hk
    have kk : k + 1 = kt ε (p + 1) := by
      have := ktpos (p + 1) (by omega)
      omega
    set V : ℤ → ℝ≥0∞ := fun j =>
      if ⌊ε * h * j / ρ⌋ ∉ S (p + 1) then before ρp ν ε d h (Al ε) K k j else 0 with hV
    have union : Pm (bad (p + 1)) ≤ ∑' j, V j := by
      have sub : bad (p + 1) ⊆ ⋃ j : ℤ,
          {ω | ⌊ε * h * j / ρ⌋ ∉ S (p + 1) ∧
            (1 : ℝ≥0∞) ≤ cnt j (update K k ω (popK (Al ε) K ω k))} := by
        rintro ω ⟨j, hS, hj⟩
        refine mem_iUnion.mpr ⟨j, hS, ?_⟩
        unfold cnt
        exact_mod_cast List.count_pos_iff.mpr hj
      refine le_trans (measure_mono sub) (le_trans (measure_iUnion_le _)
        (ENNReal.tsum_le_tsum fun j => ?_))
      simp only [hV]
      split
      · rename_i hS
        have meas : Measurable (fun ω => cnt j (update K k ω (popK (Al ε) K ω k))) := by
          simp only [cnt_eq_totalW]
          exact step_measurable (Al ε) K k _
        have markov := mul_meas_ge_le_lintegral₀ (μ := Pm) meas.aemeasurable 1
        rw [one_mul] at markov
        exact le_trans (measure_mono fun ω h' => h'.2) markov
      · rename_i hS
        have : {ω : Tape | ⌊ε * h * j / ρ⌋ ∉ S (p + 1) ∧
            (1 : ℝ≥0∞) ≤ cnt j (update K k ω (popK (Al ε) K ω k))} = ∅ := by
          ext ω; simp [hS]
        rw [this, measure_empty]
    set F : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun c => c ∉ S (p + 1)) with hF
    set far : ℤ → ℝ≥0∞ := fun j =>
      if A / ε ≤ |h * (j : ℝ)| then before ρp ν ε d h (Al ε) K k j else 0 with hfar
    have split : ∀ j, V j ≤ (∑ c ∈ F, if j ∈ cell (ε * h) ρ c then
          before ρp ν ε d h (Al ε) K k j else 0) + far j := by
      intro j
      simp only [hV]
      split
      · rename_i hS
        by_cases hI : ⌊ε * h * j / ρ⌋ ∈ Finset.Icc (-(N : ℤ)) N
        · have cF : ⌊ε * h * j / ρ⌋ ∈ F := Finset.mem_filter.mpr ⟨hI, hS⟩
          refine le_trans ?_ le_self_add
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) cF)
          rw [if_pos (mem_cell_floor s0 ρ0 j)]
        · refine le_trans ?_ le_add_self
          have big : A / ε ≤ |h * (j : ℝ)| := by
            have mem := (mem_cell s0).mp (mem_cell_floor s0 ρ0 j)
            have : A ≤ |ε * h * (j : ℝ)| := by
              rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hI
              rcases hI with k' | k'
              · have c1 : (⌊ε * h * j / ρ⌋ : ℝ) + 1 ≤ -(N : ℝ) := by
                  exact_mod_cast Int.add_one_le_iff.mpr k'
                have c2 := mul_le_mul_of_nonneg_right c1 ρ0.le
                have c3 := neg_le_abs (ε * h * (j : ℝ))
                linarith [mem.2]
              · have c1 : (N : ℝ) ≤ (⌊ε * h * j / ρ⌋ : ℝ) := by
                  exact_mod_cast k'.le
                have c2 := mul_le_mul_of_nonneg_right c1 ρ0.le
                have c3 := le_abs_self (ε * h * (j : ℝ))
                linarith [mem.1]
            rw [div_le_iff₀ ε0]
            have e : ε * h * (j : ℝ) = (h * (j : ℝ)) * ε := by ring
            rwa [e, abs_mul, abs_of_pos ε0] at this
          simp only [hfar, if_pos big]
          exact le_rfl
      · exact zero_le
    have near : (∑' j, ∑ c ∈ F, if j ∈ cell (ε * h) ρ c then
          before ρp ν ε d h (Al ε) K k j else 0)
        ≤ ENNReal.ofReal ((2 * N + 1) * Real.exp (-(e0 / 2 / ε))) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      have each : ∀ c ∈ F, (∑' j, if j ∈ cell (ε * h) ρ c then
            before ρp ν ε d h (Al ε) K k j else 0)
          ≤ ENNReal.ofReal (Real.exp (-(e0 / 2 / ε))) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        have e : (∑' j, if j ∈ cell (ε * h) ρ c then
              before ρp ν ε d h (Al ε) K k j else 0)
            = ∑ j ∈ cell (ε * h) ρ c, before ρp ν ε d h (Al ε) K k j := by
          rw [tsum_eq_sum (s := cell (ε * h) ρ c)]
          · exact Finset.sum_congr rfl fun j hj => if_pos hj
          · intro j hj; exact if_neg hj
        rw [e]
        have prev := hmass p (Finset.mem_range.mpr pP)
        have prev' : ∀ c ∈ S p, (∑ l ∈ cell (ε * h) ρ c,
              after ρp ν ε d h (Al ε) K (kt ε p) l)
            ≤ ENNReal.ofReal (Real.exp ((u p c + e0 / 2 / 2) / ε)) := by
          intro c hc'
          have e' : e0 / 2 / 2 = e0 / 4 := by ring
          rw [e']
          exact prev c hc'
        have b := hblocks p (Finset.mem_range.mpr pP) prev' c hc.1
        refine le_trans b (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        have low : reach N κ e0 L' p c < -e0 := by
          by_contra hc'
          exact hc.2 (Finset.mem_filter.mpr ⟨hc.1, not_lt.mp hc'⟩)
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) ε0.le
      refine le_trans (Finset.sum_le_sum each) ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have a := Finset.card_filter_le (Finset.Icc (-(N : ℤ)) N) (fun c => c ∉ S (p + 1))
      rw [Int.card_Icc] at a
      have b : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [b] at a
      exact_mod_cast a
    have outer : (∑' j, far j) ≤ ENNReal.ofReal (2 * Real.exp (-(1 / ε))) := by
      set m : ℕ → ℤ → ℝ≥0∞ := fun n i => meanAt r ε d h (0 + n) i with hm
      have start : ∀ j, before ρp ν ε d h (Al ε) K k j
          ≤ (K : ℝ≥0∞) * (B ^ (k + 1) * conv d h (k + 1) j) := by
        intro j
        have a := before_lin_two ρp r ν ε d h (Al ε) K (mean ε ε0) 0 k j
        rw [Nat.zero_add] at a
        refine le_trans a ?_
        rw [lin_superpose, tsum_eq_single (0 : ℤ)]
        · refine mul_le_mul' ?_ (lin_delta_crude _ B (k + 1)
            (fun n _ i => mean_le ε ε0 _ _) (k + 1) le_rfl j)
          exact le_trans (after_zero ρp ν ε d h (Al ε) K 0) (by simp)
        · intro l hl
          have : after ρp ν ε d h (Al ε) K 0 l = 0 := by
            have := after_zero ρp ν ε d h (Al ε) K l
            rw [if_neg hl] at this
            exact le_zero_iff.mp this
          rw [this, zero_mul]
      have le : (∑' j, far j)
          ≤ (K : ℝ≥0∞) * B ^ (k + 1) * tail d h (k + 1) (A / ε) := by
        unfold tail
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun j => ?_
        simp only [hfar]
        split
        · refine le_trans (start j) (le_of_eq ?_); ring
        · exact zero_le
      have kn : ((k + 1 : ℕ) : ℝ) ≤ t / (ε * d) := by
        rw [kk]
        have a := Nat.floor_le (show (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * τ / (ε * d) by positivity)
        refine le_trans a (div_le_div_of_nonneg_right ?_ εd.le)
        exact (blocktime (p + 1) (by omega)).2
      have Bpow : B ^ (k + 1) ≤ ENNReal.ofReal (Real.exp (t * (R + 1) / ε)) := by
        rw [hBdef, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have a := mul_le_mul_of_nonneg_right kn
          (mul_nonneg d0.le (show 0 ≤ R + 1 by linarith))
        have b : t / (ε * d) * (d * (R + 1)) = t * (R + 1) / ε := by field_simp
        linarith
      have tl : tail d h (k + 1) (A / ε)
          ≤ ENNReal.ofReal (2 * Real.exp (-(A ^ 2 / (4 * t) / ε))) := by
        refine le_trans (tail_le h0 d0 (Nat.le_add_left 1 k) (div_nonneg A0.le ε0.le))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
        rw [Real.exp_le_exp, neg_le_neg_iff]
        have W : wide d h = d / α := by rw [hαdef]; field_simp
        have kW : ((k + 1 : ℕ) : ℝ) * wide d h ≤ 2 * t / ε := by
          rw [W]
          have a := mul_le_mul_of_nonneg_right kn (div_nonneg d0.le α0.le)
          have b : t / (ε * d) * (d / α) = t / ε / α := by field_simp
          have c' : t / ε / α ≤ 2 * t / ε := by
            rw [div_le_iff₀ α0]
            have : 0 ≤ t / ε := div_nonneg ht.le ε0.le
            have := mul_le_mul_of_nonneg_left αhalf this
            have e : 2 * t / ε * α = 2 * (t / ε * α) := by ring
            linarith
          linarith
        have pos : 0 < ((k + 1 : ℕ) : ℝ) * wide d h := by
          have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          positivity
        have e : A ^ 2 / (4 * t) / ε = (A / ε) ^ 2 / (2 * (2 * t / ε)) := by
          field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      refine le_trans le ?_
      refine le_trans (mul_le_mul' (mul_le_mul' (le_of_eq KE) Bpow) tl) ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Real.exp (κ / ε) * Real.exp (t * (R + 1) / ε)
            * (2 * Real.exp (-(A ^ 2 / (4 * t) / ε)))
          = 2 * Real.exp ((κ + t * (R + 1) - A ^ 2 / (4 * t)) / ε) := by
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      rw [e, ← neg_div]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right ?_ ε0.le)) zero_le_two
      have : κ + t * (R + 1) + 1 ≤ A ^ 2 / (4 * t) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    refine le_trans union (le_trans (ENNReal.tsum_le_tsum split) ?_)
    rw [ENNReal.tsum_add]
    exact add_le_add near outer
  -- the target
  have hitb : Pm hit ≤ ENNReal.ofReal (Real.exp (-(ζ / ε))) := by
    set c := ⌊ε * h * i / ρ⌋ with hcdef
    have t0 : thr ≠ 0 := by rw [hthr, Ne, ENNReal.ofReal_eq_zero, not_le]; exact mul_pos Kpos (Real.exp_pos _)
    have ttop : thr ≠ ∞ := ENNReal.ofReal_ne_top
    have memi : i ∈ cell (ε * h) ρ c := mem_cell_floor s0 ρ0 i
    have xi1 : ε * h * (i : ℝ) ≤ x := by
      have a := Int.floor_le (x / (ε * h))
      rw [le_div_iff₀ s0] at a
      linarith
    have xi2 : x - ε * h < ε * h * (i : ℝ) := by
      have a := Int.lt_floor_add_one (x / (ε * h))
      rw [div_lt_iff₀ s0] at a
      linarith
    by_cases hS : c ∈ S Pn
    swap
    · have empty : hit = ∅ := by
        ext ω
        simp only [hhit, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        have : cnt i (popK (Al ε) K ω n) = 0 := by
          unfold cnt
          rw [Nat.cast_eq_zero, List.count_eq_zero]
          intro hmem
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [hm, popK, List.mem_filter] at hmem
          have a := of_decide_eq_true hmem.2
          exact hS (a Pn le_rfl (by rw [ktP, hm]))
        rw [this]
        exact pos_iff_ne_zero.mpr t0
      rw [empty, measure_empty]; exact zero_le
    have mc := (mem_cell s0).mp memi
    have close : |(c : ℝ) * ρ - x| ≤ 2 * ρ := by
      rw [abs_le]; constructor <;> linarith [mc.1, mc.2]
    have which : c = cands ∨ c = cands - 1 := by
      have up : c ≤ cands := by
        refine Int.floor_mono (div_le_div_of_nonneg_right xi1 ρ0.le)
      have low : cands - 1 ≤ c := by
        rw [hcdef, Int.le_floor, le_div_iff₀ ρ0]
        have a := (le_div_iff₀ ρ0).mp (Int.floor_le (x / ρ))
        rw [← hcands] at a
        push_cast
        linarith
      omega
    have margin := hζ c which close hS
    have expect : after ρp ν ε d h (Al ε) K n i
        ≤ ENNReal.ofReal (Real.exp ((u Pn c + ζ) / ε)) := by
      have a := hfinal c hS
      rw [ktP] at a
      exact le_trans (Finset.single_le_sum (fun _ _ => zero_le) memi) a
    have markov : thr * Pm hit ≤ ENNReal.ofReal (Real.exp ((u Pn c + ζ) / ε)) :=
      le_trans (mul_meas_ge_le_lintegral₀
        (popK_fun_measurable (Al ε) K n (cnt i)).aemeasurable _) expect
    have rhs : ENNReal.ofReal (Real.exp ((u Pn c + ζ) / ε))
        ≤ thr * ENNReal.ofReal (Real.exp (-(ζ / ε))) := by
      have Kr : (K : ℝ) = Real.exp (κ / ε) := by
        have : κ / ε = Real.log K := by
          rw [hε]; field_simp
        rw [this, Real.exp_log Kpos]
      rw [hthr, ← ENNReal.ofReal_mul (by positivity), Kr, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have e : κ / ε + -(c0 / ε) + -(ζ / ε) = (κ - c0 - ζ) / ε := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) ε0.le
    exact (ENNReal.mul_le_mul_iff_right t0 ttop).mp (le_trans markov rhs)
  -- conclusion
  have sum : Pm (⋃ q ∈ Finset.Icc 1 Pn, bad q)
      ≤ ENNReal.ofReal (Cf * Real.exp (-(e0 / 2 / ε)))
        + ENNReal.ofReal (Cg * Real.exp (-(1 / ε))) := by
    refine le_trans (measure_biUnion_finset_le _ _) (le_trans (Finset.sum_le_sum badq) ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_add,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hCf, hCg]
    refine add_le_add (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  constructor
  · have final : Pm {ω | logDensity κ d h t x K ω < (c0 : EReal)}
        ≤ ENNReal.ofReal (Cf * Real.exp (-(e0 / 2 / ε)))
          + ENNReal.ofReal (Cg * Real.exp (-(1 / ε)))
          + ENNReal.ofReal (1 * Real.exp (-(ζ / ε))) := by
      refine le_trans (measure_mono cover) (le_trans (measure_union_le _ _) ?_)
      rw [one_mul]
      exact add_le_add sum hitb
    refine lt_of_le_of_lt final ?_
    have third : ENNReal.ofReal η = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)
        + ENNReal.ofReal (η / 3) := by
      rw [← ENNReal.ofReal_add η3.le η3.le, ← ENNReal.ofReal_add (by linarith) η3.le]
      congr 1; ring
    rw [third]
    refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ ?_) ?_
    · exact (ENNReal.ofReal_lt_ofReal_iff η3).mpr g1
    · exact (ENNReal.ofReal_lt_ofReal_iff η3).mpr g2
    · exact (ENNReal.ofReal_lt_ofReal_iff η3).mpr g3
  · intro hlarge
    have hsub : {ω | ∃ j ∈ population K ω n, ε * h * (j : ℝ) ∈ region} ⊆
        ⋃ q ∈ Finset.Icc 1 Pn, bad q := by
      rintro ω ⟨j, hj, hjregion⟩
      by_contra hnone
      have hsurv : j ∈ popK (Al ε) K ω n := by
        rwa [same_if_no_bad ω hnone]
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm, popK, List.mem_filter] at hsurv
      let c : ℤ := ⌊ε * h * j / ρ⌋
      have hallowed := of_decide_eq_true hsurv.2
      have hc : c ∈ S Pn := hallowed Pn le_rfl (by rw [ktP, hm])
      have hcell := (mem_cell s0).mp (mem_cell_floor s0 ρ0 j)
      have hclose : |(c : ℝ) * ρ - ε * h * (j : ℝ)| ≤ 2 * ρ := by
        change (c : ℝ) * ρ ≤ ε * h * (j : ℝ) ∧
          ε * h * (j : ℝ) < ((c : ℝ) + 1) * ρ at hcell
        rw [abs_le]
        constructor <;> linarith [hcell.1, hcell.2]
      have hu := continuum (ε * h * (j : ℝ)) (Or.inr hjregion) c hc hclose
      have hlo := (front_range N κ e0 L' e0κ Pn c hc).1
      have he0 : e0 ≤ 1 / 2 := min_le_right _ _
      change -e0 ≤ u Pn c at hlo
      linarith
    refine ((measure_mono hsub).trans sum).trans_lt ?_
    have h1 := (ENNReal.ofReal_lt_ofReal_iff η3).mpr g1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff η3).mpr g2
    refine (ENNReal.add_lt_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add η3.le η3.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)


/-- The original pointwise estimate is the regional estimate with an empty additional region. -/
theorem upper_core (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c0 c2 : ℝ)
    (c02' : c0 < c2) (r0 R : ℝ) (r00 : 0 < r0) (r0R' : r0 ≤ R) (ℓ : ℝ) (ℓ0 : 0 < ℓ)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ r : Growth, Measurable (Function.uncurry r) →
      ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) →
      (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ r s y ∧ r s y ≤ R) →
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
      ∀ ρp : Growth, (∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, r0 ≤ ρp s y ∧ ρp s y ≤ r s y) →
      ∀ ν : OffspringLaw, ValidOffspring ν dt →
      (∀ f : Path, f.pos 0 = x → f.pos t = 0 → energy f t ≤ 2 * (κ + t * R) →
        ∀ e : ℝ, e < κ / 8 → e < min (dt * r0 ^ 2 / 64) (1 / 4) * ℓ / 2 → e < (c2 - c0) / 2 →
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t f b - cost r t f a
          ≤ κ + e - min (dt * r0 ^ 2 / 64) (1 / 4) * (b - a)) →
        (∀ s ∈ Icc (0 : ℝ) t, cost r t f s ≤ c0 + e) → False) →
      ∀ᶠ K : ℕ in atTop,
        tapeLaw ρp ν (κ / Real.log (K : ℝ)) dt dx
          {ω | logDensity κ dt dx t x K ω < (c0 : EReal)} < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, core⟩ :=
    upper_core_with_region κ hκ t ht x c0 c2 ∅ c02' r0 R r00 r0R' ℓ ℓ0 η hη
  refine ⟨δ, hδ, fun r hr hcont hbounds dt dx hd hdδ hx hxδ ρp hρp ν hν hbad => ?_⟩
  exact (core r hr hcont hbounds dt dx hd hdδ hx hxδ ρp hρp ν hν
    (fun f hf => hbad f (by simpa using hf))).mono fun _ h => h.1


end

end Lip2105

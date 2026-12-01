import CriticalScaling.Model.Kernel

/-! The upper bound: no more particles arrive than the variational formula predicts. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Elementary limits -/

lemma eps_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun K : ℕ => κ / Real.log (K : ℝ)) atTop (𝓝[>] 0) := by
  have lg : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_const_nhds (x := κ)).div_atTop lg
  · filter_upwards [lg.eventually_gt_atTop 0] with K hK
    exact div_pos hκ hK

lemma ev_le {c : ℝ} (hc : 0 < c) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ c := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hc)] with e h1 h2
  exact ⟨h1, le_of_lt h2⟩

/-- Polynomial factors are negligible on the exponential scale. -/
lemma ev_poly (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, a / e + b ≤ Real.exp (z / e) := by
  have c : 0 < min 1 (z ^ 2 / (2 * a + 2 * b + 1)) :=
    lt_min one_pos (div_pos (pow_pos hz 2) (by linarith))
  filter_upwards [ev_le c] with e ⟨e0, ec⟩
  have e1 : e ≤ 1 := le_trans ec (min_le_left _ _)
  have e2 : e * (2 * a + 2 * b + 1) ≤ z ^ 2 :=
    (le_div_iff₀ (by linarith)).mp (le_trans ec (min_le_right _ _))
  have quad := Real.quadratic_le_exp_of_nonneg (x := z / e) (div_nonneg hz.le e0.le)
  have main : a / e + b ≤ (z / e) ^ 2 / 2 := by
    rw [div_pow, div_div, div_add' _ _ _ e0.ne', div_le_div_iff₀ e0 (by positivity)]
    have k : (a + b * e) * (e * 2) ≤ z ^ 2 := by
      have : b * e ≤ b := by nlinarith only [hb, e1]
      nlinarith only [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * e by linarith), e2, e0]
    nlinarith only [mul_le_mul_of_nonneg_left k e0.le]
  have : (0 : ℝ) ≤ z / e := div_nonneg hz.le e0.le
  linarith

lemma ev_exp_small (C : ℝ) {z η : ℝ} (hz : 0 < z) (hη : 0 < η) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, C * Real.exp (-(z / e)) < η := by
  have t1 : Tendsto (fun e : ℝ => z / e) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hz
  have t2 : Tendsto (fun e : ℝ => C * Real.exp (-(z / e))) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp t1).const_mul C
  rw [mul_zero] at t2
  exact t2.eventually (gt_mem_nhds hη)

/-! ### The deterministic front of cells -/

section Front

variable (N : ℕ) (κ e0 : ℝ) (L : ℕ → ℤ → ℤ → ℝ)

def front : ℕ → Finset ℤ × (ℤ → ℝ)
  | 0 => ({0}, fun _ => κ)
  | q + 1 =>
      let S := (front q).1
      let u := (front q).2
      let w : ℤ → ℝ := fun c' =>
        if h : S.Nonempty then S.sup' h (fun c => u c - L q c c') else -e0 - 1
      ((Finset.Icc (-(N : ℤ)) N).filter (fun c' => -e0 ≤ w c'), fun c' => min κ (w c'))

def reach (q : ℕ) (c' : ℤ) : ℝ :=
  if h : (front N κ e0 L q).1.Nonempty then
    (front N κ e0 L q).1.sup' h (fun c => (front N κ e0 L q).2 c - L q c c')
  else -e0 - 1

lemma front_succ_set (q : ℕ) : (front N κ e0 L (q + 1)).1
    = (Finset.Icc (-(N : ℤ)) N).filter (fun c' => -e0 ≤ reach N κ e0 L q c') := rfl

lemma front_succ_val (q : ℕ) (c : ℤ) :
    (front N κ e0 L (q + 1)).2 c = min κ (reach N κ e0 L q c) := rfl

lemma front_subset (q : ℕ) : (front N κ e0 L q).1 ⊆ Finset.Icc (-(N : ℤ)) N := by
  cases q with
  | zero => intro c hc; simp [front] at hc; simp [hc]
  | succ q => rw [front_succ_set]; exact Finset.filter_subset _ _

lemma front_range (h : -e0 ≤ κ) (q : ℕ) (c : ℤ) (hc : c ∈ (front N κ e0 L q).1) :
    -e0 ≤ (front N κ e0 L q).2 c ∧ (front N κ e0 L q).2 c ≤ κ := by
  cases q with
  | zero => exact ⟨h, le_rfl⟩
  | succ q =>
      rw [front_succ_set, Finset.mem_filter] at hc
      rw [front_succ_val]
      exact ⟨le_min h hc.2, min_le_left _ _⟩

lemma front_back (h : -e0 ≤ κ) (q : ℕ) :
    ∀ c ∈ (front N κ e0 L q).1, ∃ z : ℕ → ℤ, z q = c ∧
      (∀ p ≤ q, z p ∈ (front N κ e0 L p).1) ∧
      ∀ p < q, (front N κ e0 L (p + 1)).2 (z (p + 1))
        ≤ (front N κ e0 L p).2 (z p) - L p (z p) (z (p + 1)) := by
  induction q with
  | zero =>
      intro c hc
      refine ⟨fun _ => c, rfl, fun p hp => ?_, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
      rw [Nat.le_zero.mp hp]; exact hc
  | succ q ih =>
      intro c' hc'
      have mem := hc'
      rw [front_succ_set, Finset.mem_filter] at mem
      have ne : (front N κ e0 L q).1.Nonempty := by
        by_contra hn
        have := mem.2
        unfold reach at this
        rw [dif_neg hn] at this
        linarith
      obtain ⟨c, hc, hsup⟩ := Finset.exists_mem_eq_sup' ne
        (fun c => (front N κ e0 L q).2 c - L q c c')
      obtain ⟨z, hz, hmem, hstep⟩ := ih c hc
      refine ⟨Function.update z (q + 1) c', by simp, fun p hp => ?_, fun p hp => ?_⟩
      · rcases Nat.eq_or_lt_of_le hp with rfl | hlt
        · simpa using hc'
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact hmem p (Nat.lt_succ_iff.mp hlt)
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
        · rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self p)),
            hz, front_succ_val]
          refine le_trans (min_le_right _ _) (le_of_eq ?_)
          unfold reach
          rw [dif_pos ne, hsup]
        · rw [Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ hlt)),
            Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hlt))]
          exact hstep p hlt

end Front

/-! ### Lattice cells -/

/-- Lattice sites whose macroscopic position lies in `[cρ, (c+1)ρ)`. -/
def cell (s ρ : ℝ) (c : ℤ) : Finset ℤ := Finset.Ico ⌈c * ρ / s⌉ ⌈(c + 1) * ρ / s⌉

lemma mem_cell {s ρ : ℝ} (hs : 0 < s) {c j : ℤ} :
    j ∈ cell s ρ c ↔ c * ρ ≤ s * j ∧ s * j < (c + 1) * ρ := by
  unfold cell
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hs, lt_div_iff₀ hs,
    mul_comm (j : ℝ) s]

lemma mem_cell_floor {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (j : ℤ) :
    j ∈ cell s ρ ⌊s * j / ρ⌋ := by
  rw [mem_cell hs]
  constructor
  · exact (le_div_iff₀ hρ).mp (Int.floor_le _)
  · exact (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one _)

lemma cell_card {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (c : ℤ) :
    ((cell s ρ c).card : ℝ) ≤ ρ / s + 1 := by
  unfold cell
  rw [Int.card_Ico]
  have h1 := Int.le_ceil (c * ρ / s)
  have h2 := Int.ceil_lt_add_one ((c + 1) * ρ / s)
  have e : (c + 1) * ρ / s = c * ρ / s + ρ / s := by ring
  have nn : (0 : ℤ) ≤ ⌈(c + 1) * ρ / s⌉ - ⌈c * ρ / s⌉ := by
    have : c * ρ / s ≤ (c + 1) * ρ / s :=
      div_le_div_of_nonneg_right (by nlinarith only [hρ]) hs.le
    exact sub_nonneg.mpr (Int.ceil_mono this)
  have cast : (((⌈(c + 1) * ρ / s⌉ - ⌈c * ρ / s⌉).toNat : ℕ) : ℝ)
      = (⌈(c + 1) * ρ / s⌉ : ℝ) - (⌈c * ρ / s⌉ : ℝ) := by
    have := Int.toNat_of_nonneg nn
    exact_mod_cast this
  rw [cast]
  linarith

/-! ### The logarithmic density -/

lemma logDensity_eq {κ dt dx t x : ℝ} {K : ℕ} {ω : Tape}
    (h : (population K ω ⌊t / (κ / Real.log K * dt)⌋₊).count
      ⌊x / (κ / Real.log K * dx)⌋ ≠ 0) :
    logDensity κ dt dx t x K ω
      = ((-(κ / Real.log K) * Real.log
          (((population K ω ⌊t / (κ / Real.log K * dt)⌋₊).count
            ⌊x / (κ / Real.log K * dx)⌋ : ℝ) / K) : ℝ) : EReal) := by
  unfold logDensity
  simp only [if_neg h]
  norm_cast

/-- A low log density means many particles at the target. -/
lemma low_density {κ dt dx t x c0 : ℝ} {K : ℕ} {ω : Tape} (hK : (0 : ℝ) < K)
    (he : 0 < κ / Real.log K)
    (h : logDensity κ dt dx t x K ω < (c0 : EReal)) :
    ENNReal.ofReal ((K : ℝ) * Real.exp (-(c0 / (κ / Real.log K))))
      ≤ cnt ⌊x / (κ / Real.log K * dx)⌋
          (population K ω ⌊t / (κ / Real.log K * dt)⌋₊) := by
  set n := ⌊t / (κ / Real.log K * dt)⌋₊ with hn
  set i := ⌊x / (κ / Real.log K * dx)⌋ with hi
  by_cases h0 : (population K ω n).count i = 0
  · have : logDensity κ dt dx t x K ω = ⊤ := by
      unfold logDensity
      simp only [← hn, ← hi, h0, if_true]
    rw [this] at h
    exact absurd h not_top_lt
  rw [logDensity_eq h0] at h
  have h' := EReal.coe_lt_coe_iff.mp h
  have pos : (0 : ℝ) < (population K ω n).count i := by
    exact_mod_cast Nat.pos_of_ne_zero h0
  set e := κ / Real.log K with hedef
  have lg : -(c0 / e) < Real.log (((population K ω n).count i : ℝ) / K) := by
    rw [← neg_div, div_lt_iff₀ he]
    nlinarith only [h']
  have := (Real.lt_log_iff_exp_lt (div_pos pos hK)).mp lg
  rw [lt_div_iff₀ hK] at this
  unfold cnt
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact this.le)

/-! ### Moment consequences -/

section Moments

variable (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ) (A : ℕ → ℤ → Prop)
  [∀ k, DecidablePred (A k)] (K : ℕ)

def meanAt (k : ℕ) (i : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx) * dt)

/-- Expected count at a site, after erasing. -/
def after (k : ℕ) (j : ℤ) : ℝ≥0∞ := ∫⁻ ω, cnt j (popK A K ω k) ∂tapeLaw r ν ε dt dx

/-- Expected count at a site one generation later, before erasing. -/
def before (k : ℕ) (j : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, cnt j (update K k ω (popK A K ω k)) ∂tapeLaw r ν ε dt dx

lemma before_le
    (hmean : ∀ (k : ℕ) (i : ℤ), (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ meanAt r ε dt dx k i)
    (k : ℕ) (j : ℤ) :
    before r ν ε dt dx A K k j
      ≤ ∑' i : ℤ, min (K : ℝ≥0∞) (after r ν ε dt dx A K k i * meanAt r ε dt dx k i)
          * mass dt dx (j - i) := by
  have h := erased_step r ν ε dt dx A K k (fun i => if i = j then 1 else 0)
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

lemma after_le_before (k : ℕ) (j : ℤ) :
    after r ν ε dt dx A K (k + 1) j ≤ before r ν ε dt dx A K k j := by
  refine lintegral_mono fun ω => ?_
  unfold cnt
  simp only [popK]
  exact_mod_cast (List.filter_sublist).count_le j

lemma after_erased (k : ℕ) (j : ℤ) (h : ¬ A k j) : after r ν ε dt dx A K k j = 0 := by
  have : ∀ ω, cnt j (popK A K ω k) = 0 := by
    intro ω
    unfold cnt
    rw [Nat.cast_eq_zero, List.count_eq_zero]
    intro hj
    cases k with
    | zero =>
        rw [popK, List.mem_filter] at hj
        exact h (of_decide_eq_true hj.2)
    | succ k =>
        rw [popK, List.mem_filter] at hj
        exact h (of_decide_eq_true hj.2)
  simp [after, this]

lemma after_zero (j : ℤ) : after r ν ε dt dx A K 0 j ≤ if j = 0 then (K : ℝ≥0∞) else 0 := by
  haveI : IsProbabilityMeasure (tapeLaw r ν ε dt dx) := by unfold tapeLaw; infer_instance
  have b : ∀ ω : Tape, cnt j (popK A K ω 0) ≤ if j = 0 then (K : ℝ≥0∞) else 0 := by
    intro ω
    unfold cnt
    have le : (popK A K ω 0).count j ≤ (List.replicate K (0 : ℤ)).count j := by
      simp only [popK]
      exact (List.filter_sublist).count_le j
    rw [List.count_replicate] at le
    split
    · exact_mod_cast le_trans le (by split <;> omega)
    · rename_i h
      have : ((0 : ℤ) == j) = false := by simpa using Ne.symm h
      rw [this] at le
      simp at le
      simp [le]
  refine le_trans (lintegral_mono b) ?_
  simp

/-- Linear domination between two generations. -/
lemma before_lin
    (hmean : ∀ (k : ℕ) (i : ℤ), (∑' n : ℕ, (n : ℝ≥0∞) *
      ν (r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ meanAt r ε dt dx k i)
    (k0 n : ℕ) (j : ℤ) :
    before r ν ε dt dx A K (k0 + n) j
      ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
          (after r ν ε dt dx A K k0) (n + 1) j := by
  have step : ∀ n : ℕ, (∀ i, after r ν ε dt dx A K (k0 + n) i
        ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
            (after r ν ε dt dx A K k0) n i) →
      ∀ j, before r ν ε dt dx A K (k0 + n) j
        ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
            (after r ν ε dt dx A K k0) (n + 1) j := by
    intro n h j
    refine le_trans (before_le r ν ε dt dx A K hmean _ j) ?_
    simp only [lin]
    refine ENNReal.tsum_le_tsum fun i => mul_le_mul_left ?_ _
    exact le_trans (min_le_right _ _) (mul_le_mul_left (h i) _)
  have all : ∀ n : ℕ, ∀ i, after r ν ε dt dx A K (k0 + n) i
      ≤ lin dt dx (fun n i => meanAt r ε dt dx (k0 + n) i)
          (after r ν ε dt dx A K k0) n i := by
    intro n
    induction n with
    | zero => intro i; simp [lin]
    | succ n ih =>
        intro i
        exact le_trans (after_le_before r ν ε dt dx A K (k0 + n) i) (step n ih i)
  exact step n (all n) j

end Moments

/-- Crude kernel bound from a uniform bound on the means. -/
lemma lin_delta_crude {d h : ℝ} (m : ℕ → ℤ → ℝ≥0∞) (B : ℝ≥0∞) (N : ℕ)
    (always : ∀ n < N, ∀ i : ℤ, m n i ≤ B) :
    ∀ n ≤ N, ∀ j, lin d h m (delta 0) n j ≤ B ^ n * conv d h n j := by
  intro n
  induction n with
  | zero => intro _ j; simp [lin, delta, conv]
  | succ n ih =>
      intro hn j
      simp only [lin, conv]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      refine le_trans (mul_le_mul_left (mul_le_mul' (ih (Nat.le_of_succ_le hn) i)
        (always n (Nat.lt_of_succ_le hn) i)) _) (le_of_eq ?_)
      rw [pow_succ]; ring

lemma growth_gap {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hda : d * a ≤ 1) :
    Real.log (1 + d * a) / d ≤ a - d * a ^ 2 / 4 := by
  set y := d * a with hy
  have y0 : 0 ≤ y := mul_nonneg hd.le ha
  have key : Real.log (1 + y) ≤ y - y ^ 2 / 4 := by
    have q : 0 ≤ y - y ^ 2 / 4 := by nlinarith only [y0, hda]
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg q)
    have h1 : y - y ^ 2 / 4 ≥ 3 * y / 4 := by nlinarith only [y0, hda]
    have h2 : (y - y ^ 2 / 4) ^ 2 ≥ (3 * y / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    nlinarith only [h2, y0, hda]
  rw [div_le_iff₀ hd]
  have : (a - d * a ^ 2 / 4) * d = y - y ^ 2 / 4 := by rw [hy]; ring
  linarith

end

end Lip2105

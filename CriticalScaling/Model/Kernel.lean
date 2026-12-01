import CriticalScaling.Jumps.JumpBasics
import CriticalScaling.Model.Moments
import CriticalScaling.Continuous.Dichotomy

/-! Convolution powers of the jump law, linear domination, and piecewise linear paths. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Convolution powers -/

def mass (d h : ℝ) (j : ℤ) : ℝ≥0∞ := migrationLaw d h {j}

lemma lintegral_migration (d h : ℝ) (f : ℤ → ℝ≥0∞) :
    (∫⁻ j, f j ∂migrationLaw d h) = ∑' j, f j * mass d h j :=
  lintegral_countable' f

lemma tsum_mass (d h : ℝ) : (∑' j, mass d h j) = 1 := by
  have := lintegral_migration d h (fun _ => 1)
  simpa using this.symm

def conv (d h : ℝ) : ℕ → ℤ → ℝ≥0∞
  | 0 => fun j => if j = 0 then 1 else 0
  | n + 1 => fun j => ∑' i, conv d h n i * mass d h (j - i)

lemma tsum_shift (f : ℤ → ℝ≥0∞) (l : ℤ) : (∑' j, f (j - l)) = ∑' j, f j :=
  (Equiv.subRight l).tsum_eq f

lemma tsum_shift_add (f : ℤ → ℝ≥0∞) (l : ℤ) : (∑' j, f (l + j)) = ∑' j, f j :=
  (Equiv.addLeft l).tsum_eq f

lemma jumpWeight_add (h θ : ℝ) (i j : ℤ) :
    jumpWeight h θ (i + j) = jumpWeight h θ i * jumpWeight h θ j := by
  unfold jumpWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; push_cast; ring

lemma conv_mgf {d h : ℝ} (hh : 0 < h) (hd : 0 < d) (θ : ℝ) (n : ℕ) :
    (∑' j, conv d h n j * jumpWeight h θ j)
      ≤ ENNReal.ofReal (Real.exp (n * (θ ^ 2 * wide d h / 2))) := by
  induction n with
  | zero =>
      rw [tsum_eq_single 0]
      · simp [conv, jumpWeight]
      · intro j hj; simp [conv, hj]
  | succ n ih =>
      have one : (∑' k, jumpWeight h θ k * mass d h k)
          ≤ ENNReal.ofReal (Real.exp (θ ^ 2 * wide d h / 2)) := by
        rw [← lintegral_migration]; exact jump_mgf hh hd θ
      have eq : (∑' j, conv d h (n + 1) j * jumpWeight h θ j)
          = (∑' i, conv d h n i * jumpWeight h θ i)
            * ∑' k, jumpWeight h θ k * mass d h k := by
        simp only [conv]
        simp_rw [← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun i => ?_
        rw [← ENNReal.tsum_mul_left]
        rw [← tsum_shift_add (fun j => conv d h n i * mass d h (j - i) * jumpWeight h θ j) i]
        refine tsum_congr fun k => ?_
        rw [add_sub_cancel_left, jumpWeight_add]; ring
      rw [eq]
      refine le_trans (mul_le_mul' ih one) (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; push_cast; ring

/-- Mass of the sites at physical distance at least `a`. -/
def tail (d h : ℝ) (n : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ∑' z : ℤ, if a ≤ |h * z| then conv d h n z else 0

lemma tail_le {d h : ℝ} (hh : 0 < h) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    tail d h n a ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * (n * wide d h))))) := by
  have W : 0 < wide d h := by unfold wide; positivity
  have nW : (0 : ℝ) < n * wide d h := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  set θ := a / (n * wide d h) with hθ
  have θ0 : 0 ≤ θ := div_nonneg ha nW.le
  have point : ∀ z : ℤ, (if a ≤ |h * z| then conv d h n z else 0)
      ≤ ENNReal.ofReal (Real.exp (-(θ * a))) *
        (conv d h n z * jumpWeight h θ z + conv d h n z * jumpWeight h (-θ) z) := by
    intro z
    split
    · rename_i hz
      have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(θ * a))) *
          (jumpWeight h θ z + jumpWeight h (-θ) z) := by
        unfold jumpWeight
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.one_le_ofReal, mul_add,
          ← Real.exp_add, ← Real.exp_add]
        rcases le_abs.mp hz with h1 | h1
        · have : 1 ≤ Real.exp (-(θ * a) + θ * (h * z)) := by
            apply Real.one_le_exp
            nlinarith
          linarith [Real.exp_pos (-(θ * a) + -θ * (h * z))]
        · have : 1 ≤ Real.exp (-(θ * a) + -θ * (h * z)) := by
            apply Real.one_le_exp
            nlinarith
          linarith [Real.exp_pos (-(θ * a) + θ * (h * z))]
      calc conv d h n z = conv d h n z * 1 := (mul_one _).symm
        _ ≤ conv d h n z * (ENNReal.ofReal (Real.exp (-(θ * a))) *
            (jumpWeight h θ z + jumpWeight h (-θ) z)) := mul_le_mul_right this _
        _ = _ := by ring
    · exact zero_le
  unfold tail
  refine le_trans (ENNReal.tsum_le_tsum point) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  refine le_trans (mul_le_mul_right (add_le_add (conv_mgf hh hd θ n)
    (conv_mgf hh hd (-θ) n)) _) (le_of_eq ?_)
  rw [neg_sq, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have e : -(θ * a) + n * (θ ^ 2 * wide d h / 2) = -(a ^ 2 / (2 * (n * wide d h))) := by
    have n0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    rw [hθ]; field_simp; ring
  rw [← two_mul, ← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add, e]

lemma tail_zero {d h a : ℝ} (ha : 0 < a) : tail d h 0 a = 0 := by
  unfold tail
  refine ENNReal.tsum_eq_zero.mpr fun z => ?_
  split
  · rename_i hz
    have : z ≠ 0 := by
      rintro rfl
      simp at hz
      linarith
    simp [conv, this]
  · rfl

/-! ### Linear domination -/

/-- The linear (uncapped) first moment recursion with site-dependent means. -/
def lin (d h : ℝ) (m : ℕ → ℤ → ℝ≥0∞) (f : ℤ → ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0 => f
  | n + 1 => fun j => ∑' i, lin d h m f n i * m n i * mass d h (j - i)

def delta (l : ℤ) : ℤ → ℝ≥0∞ := fun j => if j = l then 1 else 0

lemma lin_superpose (d h : ℝ) (m : ℕ → ℤ → ℝ≥0∞) (f : ℤ → ℝ≥0∞) (n : ℕ) (j : ℤ) :
    lin d h m f n j = ∑' l, f l * lin d h m (delta l) n j := by
  induction n generalizing j with
  | zero =>
      simp only [lin, delta]
      rw [tsum_eq_single j]
      · simp
      · intro l hl; simp [Ne.symm hl]
  | succ n ih =>
      simp only [lin]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun i => ?_
      rw [ih i]
      simp_rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun l => by ring

/-- A kernel bound: cheap growth inside a window, crude growth for the paths that leave. -/
lemma lin_delta_bound {d h : ℝ} (m : ℕ → ℤ → ℝ≥0∞) (l : ℤ) (a : ℝ) (M1 B : ℝ≥0∞)
    (hM1 : M1 ≤ B) (N : ℕ)
    (inside : ∀ n < N, ∀ i : ℤ, ¬ a ≤ |h * ((i - l : ℤ) : ℝ)| → m n i ≤ M1)
    (always : ∀ n < N, ∀ i : ℤ, m n i ≤ B) :
    ∀ n ≤ N, ∃ H : ℤ → ℝ≥0∞,
      (∀ j, lin d h m (delta l) n j ≤ M1 ^ n * conv d h n (j - l) + H j) ∧
      (∑' j, H j) ≤ B ^ n * ∑ s ∈ Finset.range n, tail d h s a := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun _ => 0, fun j => ?_, by simp⟩
      simp [lin, delta, conv, sub_eq_zero]
  | succ n ih =>
      intro hn
      obtain ⟨H, hle, hmass⟩ := ih (Nat.le_of_succ_le hn)
      have nN : n < N := Nat.lt_of_succ_le hn
      set out : ℤ → ℝ≥0∞ := fun i =>
        if a ≤ |h * ((i - l : ℤ) : ℝ)| then conv d h n (i - l) else 0 with hout
      set H' : ℤ → ℝ≥0∞ := fun j =>
        ∑' i, (H i * B + M1 ^ n * out i * B) * mass d h (j - i) with hH'
      refine ⟨H', fun j => ?_, ?_⟩
      · have step : ∀ i, lin d h m (delta l) n i * m n i
            ≤ M1 ^ (n + 1) * conv d h n (i - l) + (H i * B + M1 ^ n * out i * B) := by
          intro i
          refine le_trans (mul_le_mul_left (hle i) _) ?_
          rw [add_mul]
          have first : M1 ^ n * conv d h n (i - l) * m n i
              ≤ M1 ^ (n + 1) * conv d h n (i - l) + M1 ^ n * out i * B := by
            by_cases hi : a ≤ |h * ((i - l : ℤ) : ℝ)|
            · simp only [hout, if_pos hi]
              exact le_trans (mul_le_mul_right (always n nN i) _) le_add_self
            · refine le_trans (mul_le_mul_right (inside n nN i hi) _)
                (le_trans (le_of_eq ?_) le_self_add)
              rw [pow_succ]; ring
          calc _ ≤ (M1 ^ (n + 1) * conv d h n (i - l) + M1 ^ n * out i * B) + H i * B :=
                add_le_add first (mul_le_mul_right (always n nN i) _)
            _ = _ := by ring
        simp only [lin]
        refine le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul_left (step i) _) ?_
        simp only [add_mul (M1 ^ (n + 1) * _)]
        rw [ENNReal.tsum_add]
        refine add_le_add (le_of_eq ?_) le_rfl
        simp only [conv, mul_assoc]
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [← tsum_shift (fun i => conv d h n i * mass d h (j - l - i)) l]
        refine tsum_congr fun i => ?_
        have : j - l - (i - l) = j - i := by ring
        rw [this]
      · have total : (∑' j, H' j) = (∑' i, H i) * B + M1 ^ n * tail d h n a * B := by
          simp only [hH']
          rw [ENNReal.tsum_comm]
          have : ∀ i, (∑' j, (H i * B + M1 ^ n * out i * B) * mass d h (j - i))
              = H i * B + M1 ^ n * out i * B := by
            intro i
            rw [ENNReal.tsum_mul_left, tsum_shift (mass d h) i, tsum_mass, mul_one]
          simp only [this]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
            ENNReal.tsum_mul_left]
          congr 3
          unfold tail
          exact tsum_shift (fun z : ℤ => if a ≤ |h * (z : ℝ)| then conv d h n z else 0) l
        rw [total, Finset.sum_range_succ, mul_add]
        refine add_le_add ?_ ?_
        · refine le_trans (mul_le_mul_left hmass _) (le_of_eq ?_)
          rw [pow_succ]; ring
        · have : M1 ^ n * tail d h n a * B ≤ B ^ n * tail d h n a * B :=
            mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hM1 n) _) _
          refine le_trans this (le_of_eq ?_)
          rw [pow_succ]; ring

/-! ### Piecewise linear paths -/

section Piecewise

variable (τ : ℝ) (P : ℕ) (Y : ℕ → ℝ)

def slope (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s < P * τ then (Y (⌊s / τ⌋₊ + 1) - Y ⌊s / τ⌋₊) / τ else 0

lemma slope_measurable : Measurable (slope τ P Y) := by
  unfold slope
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · have f : Measurable (fun s : ℝ => ⌊s / τ⌋₊) :=
      Nat.measurable_floor.comp (measurable_id.div_const τ)
    exact (measurable_of_countable (fun n : ℕ => (Y (n + 1) - Y n) / τ)).comp f

lemma slope_bounded : ∃ C, ∀ s, ‖slope τ P Y s‖ ≤ C := by
  refine ⟨∑ q ∈ Finset.range P, |(Y (q + 1) - Y q) / τ|, fun s => ?_⟩
  unfold slope
  split
  · rename_i hs
    have τpos : 0 < τ := by
      by_contra h
      have : (P : ℝ) * τ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp h)
      linarith [hs.1, hs.2]
    have lt : ⌊s / τ⌋₊ < P := by
      rw [Nat.floor_lt (div_nonneg hs.1 τpos.le), div_lt_iff₀ τpos]
      exact hs.2
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun q => |(Y (q + 1) - Y q) / τ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr lt)
  · rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma slope_memLp (s : ℝ) : MemLp (slope τ P Y) 2 (volume.restrict (Icc 0 s)) := by
  obtain ⟨C, hC⟩ := slope_bounded τ P Y
  exact MemLp.of_bound (slope_measurable τ P Y).aestronglyMeasurable C
    (Eventually.of_forall hC)

def pwPath : Path where
  pos s := Y 0 + ∫ u in (0 : ℝ)..s, slope τ P Y u
  velocity := slope τ P Y
  locallySquareIntegrable s _ := slope_memLp τ P Y s
  primitive s _ := by simp

lemma slope_integrable {a b : ℝ} : IntervalIntegrable (slope τ P Y) volume a b := by
  obtain ⟨C, hC⟩ := slope_bounded τ P Y
  rw [intervalIntegrable_iff]
  haveI : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [uIoc, Real.volume_Ioc]⟩
  exact (MemLp.of_bound (slope_measurable τ P Y).aestronglyMeasurable C
    (Eventually.of_forall hC) : MemLp (slope τ P Y) 1 _).integrable le_rfl

variable {τ P Y}

lemma slope_block (hτ : 0 < τ) {q : ℕ} (hq : q < P) {u : ℝ} (h1 : q * τ ≤ u)
    (h2 : u < (q + 1) * τ) : slope τ P Y u = (Y (q + 1) - Y q) / τ := by
  have fl : ⌊u / τ⌋₊ = q := by
    have u0 : 0 ≤ u := le_trans (by positivity) h1
    rw [Nat.floor_eq_iff (div_nonneg u0 hτ.le), le_div_iff₀ hτ, div_lt_iff₀ hτ]
    exact ⟨h1, h2⟩
  have cond : 0 ≤ u ∧ u < P * τ := by
    refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    have : ((q : ℝ) + 1) ≤ P := by exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right this hτ.le
  unfold slope
  rw [if_pos cond, fl]

lemma integral_slope_block (hτ : 0 < τ) {q : ℕ} (hq : q < P) {s : ℝ} (h1 : q * τ ≤ s)
    (h2 : s ≤ (q + 1) * τ) :
    (∫ u in (q * τ)..s, slope τ P Y u) = (s - q * τ) * ((Y (q + 1) - Y q) / τ) := by
  have : (∫ u in (q * τ)..s, slope τ P Y u)
      = ∫ _ in (q * τ)..s, (Y (q + 1) - Y q) / τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume ((q + 1) * τ)] with u hu hmem
    rw [uIoc_of_le h1] at hmem
    exact slope_block hτ hq hmem.1.le (lt_of_le_of_ne (le_trans hmem.2 h2) hu)
  rw [this, intervalIntegral.integral_const, smul_eq_mul]

lemma pw_grid (hτ : 0 < τ) : ∀ q ≤ P, (pwPath τ P Y).pos (q * τ) = Y q := by
  intro q
  induction q with
  | zero => intro _; simp [pwPath]
  | succ q ih =>
      intro hq
      have prev := ih (Nat.le_of_succ_le hq)
      have le : (q : ℝ) * τ ≤ (q + 1) * τ := by nlinarith
      have blk := integral_slope_block (Y := Y) hτ (Nat.lt_of_succ_le hq) le le_rfl
      have split := intervalIntegral.integral_add_adjacent_intervals
        (slope_integrable τ P Y (a := 0) (b := q * τ))
        (slope_integrable τ P Y (a := q * τ) (b := (q + 1) * τ))
      have e : ((q + 1) * τ - q * τ) * ((Y (q + 1) - Y q) / τ) = Y (q + 1) - Y q := by
        field_simp
        ring
      simp only [pwPath, Nat.cast_add, Nat.cast_one] at prev ⊢
      rw [← split, blk, e]
      linarith

lemma pw_block (hτ : 0 < τ) {q : ℕ} (hq : q < P) {s : ℝ} (h1 : q * τ ≤ s)
    (h2 : s ≤ (q + 1) * τ) :
    (pwPath τ P Y).pos s = Y q + (s - q * τ) / τ * (Y (q + 1) - Y q) := by
  have g := pw_grid (Y := Y) hτ q hq.le
  have split := intervalIntegral.integral_add_adjacent_intervals
    (slope_integrable τ P Y (a := 0) (b := q * τ))
    (slope_integrable τ P Y (a := q * τ) (b := s))
  simp only [pwPath] at g ⊢
  rw [← split, integral_slope_block hτ hq h1 h2]
  have : (s - q * τ) * ((Y (q + 1) - Y q) / τ) = (s - q * τ) / τ * (Y (q + 1) - Y q) := by
    ring
  linarith

end Piecewise

/-! ### Windows of a function with a slope bound on each block -/

section Windows

variable {τ : ℝ} {P : ℕ} {F : ℝ → ℝ} {γ : ℕ → ℝ}

def blockSum (τ : ℝ) (γ : ℕ → ℝ) (i j : ℕ) : ℝ := ∑ q ∈ Finset.Ico i j, γ q * τ

lemma grid_window (hτ : 0 < τ)
    (hF : ∀ q < P, ∀ a b : ℝ, q * τ ≤ a → a ≤ b → b ≤ (q + 1) * τ → F b - F a ≤ γ q * (b - a))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P) : F (j * τ) - F (i * τ) ≤ blockSum τ γ i j := by
  induction j, hij using Nat.le_induction with
  | base => simp [blockSum]
  | succ j hij ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      have le : (j : ℝ) * τ ≤ (j + 1) * τ := by nlinarith
      have one := hF j (Nat.lt_of_succ_le hj) _ _ le_rfl le le_rfl
      have e : γ j * ((j + 1) * τ - j * τ) = γ j * τ := by ring
      unfold blockSum at prev ⊢
      rw [Finset.sum_Ico_succ_top hij]
      push_cast
      linarith

lemma find_block (hτ : 0 < τ) (hP : 1 ≤ P) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ P * τ) :
    ∃ q < P, (q : ℝ) * τ ≤ s ∧ s ≤ (q + 1) * τ := by
  by_cases h : s < P * τ
  · refine ⟨⌊s / τ⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (div_nonneg h0 hτ.le), div_lt_iff₀ hτ]; exact h
    · have := Nat.floor_le (div_nonneg h0 hτ.le)
      rwa [le_div_iff₀ hτ] at this
    · have := (Nat.lt_floor_add_one (s / τ)).le
      rwa [div_le_iff₀ hτ] at this
  · have eq : s = P * τ := le_antisymm h1 (not_lt.mp h)
    have c : ((P - 1 : ℕ) : ℝ) = P - 1 := by rw [Nat.cast_sub hP]; simp
    refine ⟨P - 1, by omega, ?_, ?_⟩
    · rw [c, eq]; nlinarith
    · rw [c, eq]; nlinarith

/-- Every window is bounded by some window between block times. -/
lemma window_le (hτ : 0 < τ) (hP : 1 ≤ P)
    (hF : ∀ q < P, ∀ a b : ℝ, q * τ ≤ a → a ≤ b → b ≤ (q + 1) * τ → F b - F a ≤ γ q * (b - a))
    {M : ℝ} (hM : ∀ i j : ℕ, i ≤ j → j ≤ P → blockSum τ γ i j ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P * τ) : F b - F a ≤ M := by
  have M0 : 0 ≤ M := by simpa [blockSum] using hM 0 0 le_rfl (Nat.zero_le _)
  have part : ∀ (q : ℕ), q < P → ∀ l : ℝ, 0 ≤ l → l ≤ τ →
      γ q * l ≤ if 0 ≤ γ q then γ q * τ else 0 := by
    intro q _ l l0 l1
    split
    · exact mul_le_mul_of_nonneg_left l1 (by assumption)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp (by assumption))) l0
  obtain ⟨i, iP, ia1, ia2⟩ := find_block hτ hP ha (le_trans hab hb)
  obtain ⟨j, jP, jb1, jb2⟩ := find_block hτ hP (le_trans ha hab) hb
  by_cases same : b ≤ (i + 1) * τ
  · have one := hF i iP a b ia1 hab same
    have p := part i iP (b - a) (by linarith) (by linarith)
    refine le_trans one (le_trans p ?_)
    split
    · have := hM i (i + 1) (Nat.le_succ _) iP
      simpa [blockSum] using this
    · exact M0
  have far : (i + 1) * τ < b := not_le.mp same
  -- choose the block of `b` strictly after that of `a`
  have : ∃ j < P, i < j ∧ (j : ℝ) * τ ≤ b ∧ b ≤ (j + 1) * τ := by
    refine ⟨j, jP, ?_, jb1, jb2⟩
    by_contra hc
    have : (j : ℝ) ≤ i := by exact_mod_cast not_lt.mp hc
    nlinarith
  obtain ⟨j, jP, ij, jb1, jb2⟩ := this
  have first := hF i iP a ((i + 1) * τ) ia1 ia2 le_rfl
  have last := hF j jP (j * τ) b le_rfl jb1 jb2
  have mid := grid_window hτ hF (i := i + 1) (j := j) ij jP.le
  push_cast at mid
  have p1 := part i iP ((i + 1) * τ - a) (by linarith) (by linarith)
  have p2 := part j jP (b - j * τ) (by linarith) (by linarith)
  set i' : ℕ := if 0 ≤ γ i then i else i + 1 with hi'
  set j' : ℕ := if 0 ≤ γ j then j + 1 else j with hj'
  have le' : i' ≤ j' := by
    rw [hi', hj']; split <;> split <;> omega
  have jP' : j' ≤ P := by rw [hj']; split <;> omega
  have sum : blockSum τ γ i' j'
      = (if 0 ≤ γ i then γ i * τ else 0) + blockSum τ γ (i + 1) j
        + (if 0 ≤ γ j then γ j * τ else 0) := by
    have lo : blockSum τ γ i' j'
        = (if 0 ≤ γ i then γ i * τ else 0) + blockSum τ γ (i + 1) j' := by
      rw [hi']
      split
      · unfold blockSum
        have : i < j' := by rw [hj']; split <;> omega
        rw [Finset.sum_eq_sum_Ico_succ_bot this]
      · rw [zero_add]
    have hi : blockSum τ γ (i + 1) j'
        = blockSum τ γ (i + 1) j + (if 0 ≤ γ j then γ j * τ else 0) := by
      rw [hj']
      split
      · unfold blockSum
        rw [Finset.sum_Ico_succ_top (show i + 1 ≤ j by omega)]
      · rw [add_zero]
    rw [lo, hi, add_assoc]
  have := hM i' j' le' jP'
  linarith

/-- Windows starting at zero are bounded by block windows starting at zero. -/
lemma prefix_le (hτ : 0 < τ) (hP : 1 ≤ P)
    (hF : ∀ q < P, ∀ a b : ℝ, q * τ ≤ a → a ≤ b → b ≤ (q + 1) * τ → F b - F a ≤ γ q * (b - a))
    {M : ℝ} (hM : ∀ j : ℕ, j ≤ P → blockSum τ γ 0 j ≤ M)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ P * τ) : F b - F 0 ≤ M := by
  obtain ⟨j, jP, jb1, jb2⟩ := find_block hτ hP hb0 hb
  have mid := grid_window hτ hF (i := 0) (j := j) (Nat.zero_le _) jP.le
  have last := hF j jP (j * τ) b le_rfl jb1 jb2
  simp only [Nat.cast_zero, zero_mul] at mid
  by_cases hg : 0 ≤ γ j
  · have p : γ j * (b - j * τ) ≤ γ j * τ :=
      mul_le_mul_of_nonneg_left (by linarith) hg
    have s : blockSum τ γ 0 (j + 1) = blockSum τ γ 0 j + γ j * τ := by
      unfold blockSum; rw [Finset.sum_Ico_succ_top (Nat.zero_le _)]
    have := hM (j + 1) jP
    linarith
  · have p : γ j * (b - j * τ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hg)) (by linarith)
    have := hM j jP.le
    linarith

end Windows

/-- A strictly viable path bounds the variational value by its largest cost. -/
lemma value_le {r : Growth} {t κ x m : ℝ} (ht : 0 ≤ t)
    (hi : ∀ z : Path, IntervalIntegrable (integrand r t z) volume 0 t)
    (z : Path) (h0 : z.pos 0 = x) (h1 : z.pos t = 0)
    (viable : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t z b - cost r t z a < κ)
    (bound : ∀ s ∈ Icc (0 : ℝ) t, cost r t z s ≤ m) :
    cutoffValue r κ t x ≤ (m : EReal) := by
  unfold cutoffValue
  apply sSup_le
  rintro w ⟨⟨τ, hτ⟩, rfl⟩
  have hb := hτ.1 z
  have mem0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have zero : cost r t z 0 = 0 := by simp [cost]
  have val : action r t z 0 (τ z) = cost r t z (τ z) := by
    rw [action_eq (hi z) mem0 hb, zero, sub_zero]
  refine le_trans (sInf_le (show (action r t z 0 (τ z) : EReal) ∈ _ from ?_)) ?_
  · refine ⟨z, h0, h1, fun a ha => ?_, rfl⟩
    rw [action_eq (hi z) ⟨ha.1, le_trans ha.2 hb.2⟩ hb]
    exact viable a (τ z) ha.1 ha.2 hb.2
  · rw [val]
    exact EReal.coe_le_coe_iff.mpr (bound _ hb)

end

end Lip2105

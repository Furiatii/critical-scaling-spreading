import CriticalScaling.Counterexamples.TiltedAtom
import CriticalScaling.Counterexamples.WeightedMoment

/-! Vacancy at the target for the moving-line rate on any sufficiently fine mesh. -/

namespace Refute2105

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2105_06985
open scoped ENNReal BigOperators

noncomputable section

def meanAt (ε dt dx : ℝ) (k : ℕ) (i : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + dt * rate (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx))

def arrivalWeight (ε dt dx : ℝ) (k : ℕ) (i : ℤ) : ℝ≥0∞ :=
  meanAt ε dt dx k i * weight dx i

def growthExponent (dt dx : ℝ) : ℝ := (21 / 20) * dt + (9 * dt / 2 + 3 * dx / 2)

lemma meanAt_ge_one (ε dt dx : ℝ) (k : ℕ) (i : ℤ) (hdt : 0 < dt) :
    1 ≤ meanAt ε dt dx k i := by
  rw [meanAt, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    have h := one_le_rate (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)
    nlinarith)

lemma arrival_bound {ε dt dx : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10) (k : ℕ) (i : ℤ) :
    (∫⁻ z, arrivalWeight ε dt dx k (i + z) ∂migrationLaw dt dx)
      ≤ weight dx i * ENNReal.ofReal (Real.exp (growthExponent dt dx)) := by
  let hit (z : ℤ) : Prop := ε * ((i + z : ℤ) : ℝ) * dx = 3 * (ε * (k : ℝ) * dt)
  classical
  let atom (z : ℤ) : ℝ≥0∞ := if hit z then weight dx z else 0
  let Q := ENNReal.ofReal (Real.exp (9 * dt / 2 + 3 * dx / 2))
  have hr (z : ℤ) : arrivalWeight ε dt dx k (i+z) =
      weight dx i * (ENNReal.ofReal (1+dt) * weight dx z + ENNReal.ofReal dt * atom z) := by
    unfold arrivalWeight meanAt rate atom
    rw [weight_add]
    change ENNReal.ofReal (1 + dt * (if hit z then 2 else 1)) * (weight dx i * weight dx z) = _
    by_cases h : hit z
    · simp only [if_pos h]
      have heq : 1 + dt * 2 = (1 + dt) + dt := by ring
      rw [heq, ENNReal.ofReal_add (by positivity) hdt.le]
      ring
    · simp [if_neg h]
      ring
  have hrat : dx / Real.sqrt dt ≤ 1 / 20 := by
    have hs : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
    have hhalf : Real.sqrt dt ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num at hdt4 ⊢
      exact hdt4
    apply (div_le_iff₀ hs).mpr
    calc
      dx ≤ dt / 10 := hdx10
      _ = (Real.sqrt dt)^2 / 10 := by rw [Real.sq_sqrt hdt.le]
      _ = Real.sqrt dt * (Real.sqrt dt / 10) := by ring
      _ ≤ Real.sqrt dt * ((1 / 2) / 10) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf (by norm_num)) hs.le
      _ = (1 / 20) * Real.sqrt dt := by ring
  have hhit : (∫⁻ z, atom z ∂migrationLaw dt dx)
      ≤ ENNReal.ofReal (1 / 20) * Q := by
    by_cases h : ∃ j : ℤ, hit j
    · obtain ⟨j, hj⟩ := h
      have hiff (z : ℤ) : hit z ↔ z = j := by
        constructor
        · intro hz
          change ε * ((i + z : ℤ) : ℝ) * dx = 3 * (ε * (k : ℝ) * dt) at hz
          change ε * ((i + j : ℤ) : ℝ) * dx = 3 * (ε * (k : ℝ) * dt) at hj
          push_cast at hz hj
          have hprod : ε * dx * ((z : ℝ) - j) = 0 := by linear_combination hz - hj
          have hzero := (mul_eq_zero.mp hprod).resolve_left (mul_pos hε hdx).ne'
          exact_mod_cast sub_eq_zero.mp hzero
        · rintro rfl
          exact hj
      have hatom : atom = fun z => if z = j then weight dx z else 0 := by
        funext z
        simp only [atom, hiff]
      rw [hatom]
      exact (tilted_atom_bound hdt hdx j).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hrat) _)
    · have hz (z : ℤ) : ¬ hit z := fun hz => h ⟨z,hz⟩
      simp [atom, hz]
  have hcoef :
      ENNReal.ofReal (1 + dt) * Q + ENNReal.ofReal dt * (ENNReal.ofReal (1 / 20) * Q)
        ≤ ENNReal.ofReal (Real.exp (growthExponent dt dx)) := by
    have hEq : ENNReal.ofReal (1 + dt) * Q +
        ENNReal.ofReal dt * (ENNReal.ofReal (1 / 20) * Q) =
        ENNReal.ofReal ((1 + (21 / 20) * dt) * Real.exp (9 * dt / 2 + 3 * dx / 2)) := by
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hdt.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      unfold Q
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [hEq, growthExponent, Real.exp_add ((21/20)*dt) (9*dt/2 + 3*dx/2)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp ((21/20)*dt))
        (Real.exp_pos _).le)
  simp_rw [hr]
  rw [lintegral_const_mul _ (measurable_of_countable _),
    lintegral_add_left (measurable_of_countable _) _,
    lintegral_const_mul _ (measurable_of_countable _),
    lintegral_const_mul _ (measurable_of_countable _)]
  refine mul_le_mul_right ?_ _
  exact (add_le_add (mul_le_mul_right (jump_moment hdt hdx) _)
    (mul_le_mul_right hhit _)).trans hcoef

lemma measurable_weightedTotal_population (K n : ℕ) (w : ℤ → ℝ≥0∞) :
    Measurable (fun ω : Tape => weightedTotal w (population K ω n)) := by
  let : MeasurableSpace Population := ⊤
  have hm : Measurable (fun ω : Tape => population K ω n) :=
    measurable_to_countable' fun p => block_le _ _ (population_measurable K n p)
  exact (measurable_from_top (f := weightedTotal w)).comp hm

lemma weightedTotal_mul_const (w : ℤ → ℝ≥0∞) (b : ℝ≥0∞) (p : Population) :
    weightedTotal (fun i => w i * b) p = weightedTotal w p * b := by
  induction p with
  | nil => simp [weightedTotal]
  | cons i p ih =>
    change w i * b + weightedTotal (fun i => w i * b) p = (w i + weightedTotal w p) * b
    rw [ih, add_mul]

lemma mean_weight_step {ε dt dx : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10) (K k : ℕ) :
    (∫⁻ ω, weightedTotal (arrivalWeight ε dt dx (k+1)) (population K ω (k+1)) ∂
      tapeLaw rate (law dt) ε dt dx) ≤
      (∫⁻ ω, weightedTotal (arrivalWeight ε dt dx k) (population K ω k) ∂
        tapeLaw rate (law dt) ε dt dx) *
          ENNReal.ofReal (Real.exp (growthExponent dt dx)) := by
  set C := ENNReal.ofReal (Real.exp (growthExponent dt dx))
  have hmean (i : ℤ) : (∑' n : ℕ, (n : ℝ≥0∞) *
      law dt (rate (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) n) ≤ meanAt ε dt dx k i := by
    have hpos := one_le_rate (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)
    rw [law_mean (mul_nonneg (by linarith) hdt.le), meanAt, mul_comm dt]
  have s := weighted_step rate (law dt) ε dt dx K k
    (arrivalWeight ε dt dx (k+1)) (meanAt ε dt dx k)
    (fun i => weight dx i * C) hmean
    (arrival_bound hε hdt hdx hdt4 hdx10 (k+1))
  have hweight : (fun i => meanAt ε dt dx k i * (weight dx i * C)) =
      fun i => arrivalWeight ε dt dx k i * C := by
    funext i
    simp [arrivalWeight, mul_assoc]
  rw [hweight] at s
  simp_rw [weightedTotal_mul_const] at s
  rwa [lintegral_mul_const _ (measurable_weightedTotal_population K k _)] at s

lemma mean_weight_bound {ε dt dx : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10) (K n : ℕ) :
    (∫⁻ ω, weightedTotal (arrivalWeight ε dt dx n) (population K ω n) ∂
      tapeLaw rate (law dt) ε dt dx) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * dt + n * growthExponent dt dx)) := by
  induction n with
  | zero =>
    have hzero (ω : Tape) :
        weightedTotal (arrivalWeight ε dt dx 0) (population K ω 0) =
          (K : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * dt) := by
      simp [weightedTotal, arrivalWeight, meanAt, population, weight, rate, nsmul_eq_mul, mul_comm]
    have hP : tapeLaw rate (law dt) ε dt dx univ = 1 := by unfold tapeLaw; exact measure_univ
    simp only [hzero, lintegral_const, hP, mul_one, Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (by simpa [add_comm] using Real.add_one_le_exp (2*dt))) _
  | succ n ih =>
    refine (mean_weight_step hε hdt hdx hdt4 hdx10 K n).trans
      ((mul_le_mul_left ih _).trans_eq ?_)
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    push_cast
    ring

lemma rightTail_bound {ε dt dx : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10)
    (K n : ℕ) (i : ℤ) (hK : (0 : ℝ) < K) :
    tapeLaw rate (law dt) ε dt dx {ω | ∃ j ∈ population K ω n, i ≤ j} ≤
      ENNReal.ofReal (Real.exp (Real.log K + (2 * dt + n * growthExponent dt dx) - 3 * dx * i)) := by
  let P := tapeLaw rate (law dt) ε dt dx
  let w := arrivalWeight ε dt dx n
  let A : Set Tape := {ω | ∃ j ∈ population K ω n, i ≤ j}
  have hweight : A ⊆ {ω | weight dx i ≤ weightedTotal w (population K ω n)} := by
    rintro ω ⟨j, hj, hij⟩
    have hijReal : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hwi : weight dx i ≤ weight dx j := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hijReal (by positivity)))
    have hwj : weight dx j ≤ w j := by
      simpa [w, arrivalWeight] using
        mul_le_mul_left (meanAt_ge_one ε dt dx n j hdt) (weight dx j)
    exact hwi.trans (hwj.trans (List.le_sum_of_mem (List.mem_map_of_mem hj)))
  have hmarkov : weight dx i * P A ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * dt + n * growthExponent dt dx)) :=
    (mul_le_mul_right (measure_mono hweight) _).trans
      ((mul_meas_ge_le_lintegral₀ (measurable_weightedTotal_population K n w).aemeasurable _).trans
        (mean_weight_bound hε hdt hdx hdt4 hdx10 K n))
  have hcast : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log K)) := by
    rw [Real.exp_log hK, ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmarkov
  have hpos : weight dx i ≠ 0 := by simp [weight, Real.exp_pos]
  have hfinite : weight dx i ≠ ⊤ := by simp [weight]
  apply (ENNReal.mul_le_mul_iff_right hpos hfinite).mp
  rw [weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hexp : 3 * dx * (i : ℝ) +
      (Real.log K + (2 * dt + n * growthExponent dt dx) - 3 * dx * i) =
        Real.log K + (2 * dt + n * growthExponent dt dx) := by ring
  rwa [hexp]

/-- Vacancy of the target site for every fine time and space mesh. -/
theorem uniform_vacancy_bound {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10)
    (K : ℕ) (hlog : 100 ≤ Real.log (K : ℝ)) :
    let ε := 3 / Real.log (K : ℝ)
    let n := ⌊1 / (ε * dt)⌋₊
    let i := ⌊3 / (ε * dx)⌋
    tapeLaw rate (law dt) ε dt dx
      {ω | (population K ω n).count i ≠ 0} ≤
        ENNReal.ofReal (Real.exp (1 - (3/10)/ε)) := by
  dsimp only
  set ε : ℝ := 3 / Real.log (K : ℝ) with hεdef
  set n : ℕ := ⌊1 / (ε * dt)⌋₊ with hndef
  set i : ℤ := ⌊3 / (ε * dx)⌋ with hidef
  set P := tapeLaw rate (law dt) ε dt dx with hPdef
  set A : Set Tape := {ω | (population K ω n).count i ≠ 0} with hA
  have hε : 0 < ε := div_pos (by norm_num) (by linarith)
  have hlogε : Real.log (K : ℝ) = 3 / ε := by rw [hεdef]; field_simp
  have hK : (0 : ℝ) < K := by
    have hK0 : K ≠ 0 := by
      intro e; rw [e, Nat.cast_zero, Real.log_zero] at hlog; norm_num at hlog
    exact_mod_cast Nat.pos_of_ne_zero hK0
  have hsubset : A ⊆ {ω | ∃ j ∈ population K ω n, i ≤ j} := fun _ hω =>
    ⟨i, List.count_pos_iff.mp (Nat.pos_of_ne_zero hω), le_rfl⟩
  have hexp : Real.log K + (2 * dt + n * growthExponent dt dx) - 3 * dx * i
      ≤ 1 - (3/10)/ε := by
    have hn : (n : ℝ) ≤ 1 / (ε * dt) := Nat.floor_le (by positivity)
    have ha : growthExponent dt dx ≤ (57 / 10) * dt := by unfold growthExponent; linarith
    have hnBound : (n : ℝ) * growthExponent dt dx ≤ (57 / 10) / ε := by
      calc
        _ ≤ (n : ℝ) * ((57 / 10) * dt) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ ≤ (1 / (ε * dt)) * ((57 / 10) * dt) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by field_simp
    have hi : 3 / (ε * dx) - 1 ≤ (i : ℝ) := (Int.sub_one_lt_floor _).le
    have hloc : 9 / ε - 3 * dx ≤ 3 * dx * i := by
      have hv := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3 * dx)
      have he : 3*dx * (3/(ε*dx)-1) = 9/ε-3*dx := by field_simp; ring
      linarith
    calc
      _ ≤ 3 / ε + (57 / 10) / ε - 9 / ε + (2 * dt + 3 * dx) := by
        rw [hlogε]
        linarith
      _ = 2 * dt + 3 * dx - (3/10) / ε := by ring
      _ ≤ _ := by linarith
  exact (measure_mono hsubset).trans ((rightTail_bound hε hdt hdx hdt4 hdx10 K n i hK).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)))

end

end Refute2105

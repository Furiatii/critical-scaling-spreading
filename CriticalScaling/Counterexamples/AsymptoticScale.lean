import CriticalScaling.Counterexamples.UniformVacancy
import CriticalScaling.Counterexamples.CounterexampleValue

/-! Vacancy and the stopping value for asymptotically critical scales. -/

namespace Refute2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

/-- An upper bound on the effective cutoff gives a vacancy estimate on every fine mesh. -/
theorem vacancy_with_scale_gap {ε dt dx b : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10)
    (K : ℕ) (hK : (0 : ℝ) < K) (hb : ε * Real.log (K : ℝ) ≤ b) :
    let n := ⌊1 / (ε * dt)⌋₊
    let i := ⌊3 / (ε * dx)⌋
    tapeLaw rate (law dt) ε dt dx
      {ω | (population K ω n).count i ≠ 0} ≤
        ENNReal.ofReal (Real.exp (1 - (33 / 10 - b) / ε)) := by
  dsimp only
  let n : ℕ := ⌊1 / (ε * dt)⌋₊
  let i : ℤ := ⌊3 / (ε * dx)⌋
  have hsubset : {ω : Tape | (population K ω n).count i ≠ 0} ⊆
      {ω | ∃ j ∈ population K ω n, i ≤ j} := fun _ hω =>
    ⟨i, List.count_pos_iff.mp (Nat.pos_of_ne_zero hω), le_rfl⟩
  have hlog : Real.log (K : ℝ) ≤ b / ε := (le_div_iff₀ hε).mpr
    (by simpa only [mul_comm] using hb)
  have hn : (n : ℝ) ≤ 1 / (ε * dt) := Nat.floor_le (by positivity)
  have hgrowth : growthExponent dt dx ≤ (57 / 10) * dt := by
    unfold growthExponent
    linarith only [hdx10]
  have hsteps : (n : ℝ) * growthExponent dt dx ≤ (57 / 10) / ε := by
    calc
      _ ≤ (n : ℝ) * ((57 / 10) * dt) := mul_le_mul_of_nonneg_left hgrowth (by positivity)
      _ ≤ (1 / (ε * dt)) * ((57 / 10) * dt) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by field_simp
  have hi : 3 / (ε * dx) - 1 ≤ (i : ℝ) := (Int.sub_one_lt_floor _).le
  have hposition : 9 / ε - 3 * dx ≤ 3 * dx * i := by
    calc
      _ = 3 * dx * (3 / (ε * dx) - 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hrounding : 2 * dt + 3 * dx ≤ 1 := by linarith only [hdt4, hdx10]
  have hexponent : Real.log K + (2 * dt + n * growthExponent dt dx) - 3 * dx * i ≤
      1 - (33 / 10 - b) / ε := by
    calc
      _ ≤ b / ε + (57 / 10) / ε - 9 / ε + (2 * dt + 3 * dx) := by
        linarith only [hlog, hsteps, hposition]
      _ = 2 * dt + 3 * dx - (33 / 10 - b) / ε := by ring
      _ ≤ _ := sub_le_sub_right hrounding _
  exact (measure_mono hsubset).trans ((rightTail_bound hε hdt hdx hdt4 hdx10 K n i hK).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexponent)))

/-- For every asymptotically critical scale in the stated interval, the formula has a
finite value at the witness point while the target site is vacant uniformly in the mesh. -/
theorem approximate_scale_counterexample (ε : ℕ → ℝ) {κ : ℝ}
    (hlo : (5 / 2 : ℝ) < κ) (hhi : κ < 33 / 10)
    (hε : ∀ᶠ K in atTop, 0 < ε K)
    (hlim : Tendsto (fun K : ℕ => ε K * Real.log (K : ℝ)) atTop (𝓝 κ)) :
    cutoffValue rate κ 1 3 = ((5 / 2 : ℝ) : EReal) ∧
    ∀ η > (0 : ℝ), ∀ᶠ K : ℕ in atTop,
      ∀ dt dx : ℝ, 0 < dt → 0 < dx → dt ≤ 1 / 4 → dx ≤ dt / 10 →
        tapeLaw rate (law dt) (ε K) dt dx
          {ω | (population K ω ⌊1 / (ε K * dt)⌋₊).count ⌊3 / (ε K * dx)⌋ ≠ 0} <
            ENNReal.ofReal η := by
  refine ⟨witness_cutoffValue_eq_of_gt hlo, ?_⟩
  intro η hη
  let b : ℝ := (κ + 33 / 10) / 2
  let gap : ℝ := 33 / 10 - b
  let power : ℝ := gap / b
  have hb : 0 < b := by dsimp [b]; linarith only [hlo, hhi]
  have hκb : κ < b := by dsimp [b]; linarith only [hhi]
  have hgap : 0 < gap := by dsimp [gap, b]; linarith only [hhi]
  have hpower : 0 < power := div_pos hgap hb
  have hlog : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbounded : ∀ᶠ K in atTop, ε K * Real.log (K : ℝ) < b :=
    hlim.eventually (Iio_mem_nhds hκb)
  have hlarge : ∀ᶠ K : ℕ in atTop, (2 - Real.log η) / power ≤ Real.log (K : ℝ) :=
    hlog.eventually (eventually_ge_atTop _)
  have hpositive : ∀ᶠ K : ℕ in atTop, 1 ≤ K := eventually_ge_atTop 1
  filter_upwards [hε, hbounded, hlarge, hpositive] with K hKε hKb hKlarge hKpositive
  intro dt dx hdt hdx hdt4 hdx10
  have hK : (0 : ℝ) < K := by exact_mod_cast hKpositive
  have hscaled : power * Real.log (K : ℝ) ≤ gap / ε K := by
    apply (le_div_iff₀ hKε).mpr
    calc
      _ = power * (ε K * Real.log (K : ℝ)) := by ring
      _ ≤ power * b := mul_le_mul_of_nonneg_left hKb.le hpower.le
      _ = gap := div_mul_cancel₀ gap hb.ne'
  have hsize := (div_le_iff₀ hpower).mp hKlarge
  have hsmall : 1 - gap / ε K < Real.log η := by linarith only [hscaled, hsize]
  refine (vacancy_with_scale_gap hKε hdt hdx hdt4 hdx10 K hK hKb.le).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff hη).mpr
  rw [← Real.exp_log hη]
  exact Real.exp_lt_exp.mpr hsmall

/-- The extended-real log density converges to positive infinity at the witness,
uniformly over the same meshes. Its finite proposed value is supplied by
`approximate_scale_counterexample`. -/
theorem eventually_infinite_logDensity_of_approximate_scale (ε : ℕ → ℝ) {κ : ℝ}
    (hlo : (5 / 2 : ℝ) < κ) (hhi : κ < 33 / 10)
    (hε : ∀ᶠ K in atTop, 0 < ε K)
    (hlim : Tendsto (fun K : ℕ => ε K * Real.log (K : ℝ)) atTop (𝓝 κ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∀ dt dx : ℝ,
      0 < dt → 0 < dx → dt ≤ 1 / 4 → dx ≤ dt / 10 →
        tapeLaw rate (law dt) (ε K) dt dx
          {ω | logDensity (ε K * Real.log (K : ℝ)) dt dx 1 3 K ω ≠ ⊤} < ENNReal.ofReal η := by
  have hsmall := (approximate_scale_counterexample ε hlo hhi hε hlim).2 η hη
  have hlarge : ∀ᶠ K : ℕ in atTop, 2 ≤ K := eventually_ge_atTop 2
  filter_upwards [hsmall, hlarge] with K hK hlarge
  intro dt dx hdt hdx hdt4 hdx10
  have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hlarge
  have hlog : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith only [hKreal])
  have hdivide : ε K * Real.log (K : ℝ) / Real.log (K : ℝ) = ε K :=
    mul_div_cancel_right₀ _ hlog.ne'
  refine lt_of_le_of_lt (measure_mono ?_) (hK dt dx hdt hdx hdt4 hdx10)
  intro ω hω hzero
  apply hω
  unfold logDensity
  dsimp only
  rw [hdivide, if_pos hzero]

/-- At the exact critical scale the occupancy estimate needs only K ≥ 2. -/
theorem critical_vacancy_bound {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hdt4 : dt ≤ 1 / 4) (hdx10 : dx ≤ dt / 10) (K : ℕ) (hK : 2 ≤ K) :
    let ε := 3 / Real.log (K : ℝ)
    let n := ⌊1 / (ε * dt)⌋₊
    let i := ⌊3 / (ε * dx)⌋
    tapeLaw rate (law dt) ε dt dx {ω | (population K ω n).count i ≠ 0} ≤
      ENNReal.ofReal (Real.exp (1 - Real.log (K : ℝ) / 10)) := by
  dsimp only
  set ε : ℝ := 3 / Real.log (K : ℝ) with hεdef
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hε : 0 < ε := div_pos (by norm_num) hlog
  have hscale : ε * Real.log (K : ℝ) ≤ 3 := by
    rw [hεdef, div_mul_cancel₀ _ hlog.ne']
  have hgap : (33 / 10 - 3 : ℝ) / ε = Real.log (K : ℝ) / 10 := by
    rw [hεdef]
    field_simp <;> norm_num
  rw [← hgap]
  exact vacancy_with_scale_gap hε hdt hdx hdt4 hdx10 K (by linarith) hscale


end Refute2105

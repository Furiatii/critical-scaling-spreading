import CriticalScaling.Model.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Point mass bounds for the rounded Gaussian walk, on the time scale used
to estimate occupancy of a narrow band. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2105_06985
open scoped ENNReal

noncomputable section

private lemma centered_cell_average {d h : ℝ} (hd : 0 < d) (x : ℝ) :
    (∫ z in (x - h / 2)..(x + h / 2), dens d z) =
      ∫ u in (-(h / 2))..(h / 2), (dens d (x + u) + dens d (x - u)) / 2 := by
  have hi : IntervalIntegrable (fun u => dens d (x + u)) volume (-(h / 2)) (h / 2) :=
    ((dens_continuous hd).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => dens d (x - u)) volume (-(h / 2)) (h / 2) :=
    ((dens_continuous hd).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left]
  rw [show x + -(h / 2) = x - h / 2 by ring, show x - -(h / 2) = x + h / 2 by ring]
  ring

private lemma dens_average_eq {d : ℝ} (hd : 0 < d) (x u : ℝ) :
    (dens d (x + u) + dens d (x - u)) / 2 =
      dens d x * Real.exp (-u ^ 2 / (2 * d)) * Real.cosh (x * u / d) := by
  rw [dens_eq hd (x + u), dens_eq hd (x - u), dens_eq hd x, Real.cosh_eq]
  have hp : -(x + u) ^ 2 / (2 * d) = -x ^ 2 / (2 * d) + -u ^ 2 / (2 * d) + -(x * u / d) := by ring
  have hm : -(x - u) ^ 2 / (2 * d) = -x ^ 2 / (2 * d) + -u ^ 2 / (2 * d) + x * u / d := by ring
  rw [hp, hm]
  simp only [Real.exp_add]
  ring

private lemma dens_cell_lower {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (x : ℝ) :
    h * dens d x ≤ Real.exp (h ^ 2 / (8 * d)) *
      (∫ z in (x - h / 2)..(x + h / 2), dens d z) := by
  have hab : -(h / 2) ≤ h / 2 := by linarith
  have cmp (u : ℝ) (hu : u ∈ Icc (-(h / 2)) (h / 2)) :
      dens d x * Real.exp (-(h ^ 2 / (8 * d))) ≤ (dens d (x + u) + dens d (x - u)) / 2 := by
    rw [dens_average_eq hd x u]
    have hu2 : u ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity : 0 ≤ h / 2)]
      exact abs_le.mpr hu)
    have he : Real.exp (-(h ^ 2 / (8 * d))) ≤ Real.exp (-u ^ 2 / (2 * d)) := by
      apply Real.exp_le_exp.mpr
      rw [show -(h ^ 2 / (8 * d)) = -(h / 2) ^ 2 / (2 * d) by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg hu2) (by positivity)
    have hc : 1 ≤ Real.cosh (x * u / d) := by
      rw [Real.cosh_eq]
      linarith only [Real.add_one_le_exp (x * u / d), Real.add_one_le_exp (-(x * u / d))]
    exact (mul_le_mul_of_nonneg_left he (dens_nonneg x)).trans
      (le_mul_of_one_le_right (mul_nonneg (dens_nonneg x) (Real.exp_pos _).le) hc)
  have hi : IntervalIntegrable (fun u => (dens d (x + u) + dens d (x - u)) / 2)
      volume (-(h / 2)) (h / 2) :=
    (((dens_continuous hd).comp (continuous_const.add continuous_id)).add
      ((dens_continuous hd).comp (continuous_const.sub continuous_id))).div_const _
      |>.intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi cmp
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show h / 2 - -(h / 2) = h by ring, ← centered_cell_average hd x] at bound
  have cancel : Real.exp (h ^ 2 / (8 * d)) * Real.exp (-(h ^ 2 / (8 * d))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp (h ^ 2 / (8 * d)) * (h * (dens d x * Real.exp (-(h ^ 2 / (8 * d))))) := by
      rw [show Real.exp (h ^ 2 / (8 * d)) * (h * (dens d x * Real.exp (-(h ^ 2 / (8 * d))))) =
        h * dens d x * (Real.exp (h ^ 2 / (8 * d)) * Real.exp (-(h ^ 2 / (8 * d)))) by ring,
        cancel, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le

private lemma dens_cell_upper {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hh2 : h ^ 2 ≤ d) (x : ℝ) :
    (∫ z in (x - h / 2)..(x + h / 2), dens d z) ≤
      Real.exp (h ^ 2 / (2 * d)) * (h * dens (d + h ^ 2) x) := by
  have hD : 0 < d + h ^ 2 := by positivity
  have hD2 : d + h ^ 2 ≤ 2 * d := by linarith
  have hratio : (Real.sqrt (2 * Real.pi * d))⁻¹ ≤
      Real.exp (h ^ 2 / (2 * d)) * (Real.sqrt (2 * Real.pi * (d + h ^ 2)))⁻¹ := by
    have sd : 0 < Real.sqrt (2 * Real.pi * d) := by positivity
    have sD : 0 < Real.sqrt (2 * Real.pi * (d + h ^ 2)) := by positivity
    have hsqrt : Real.sqrt ((d + h ^ 2) / d) ≤ Real.exp (h ^ 2 / (2 * d)) := by
      apply (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩)
      rw [show (d + h ^ 2) / d = 1 + h ^ 2 / d by field_simp,
        show Real.exp (h ^ 2 / (2 * d)) ^ 2 = Real.exp (h ^ 2 / d) by
          rw [pow_two, ← Real.exp_add]; congr 1; ring]
      linarith only [Real.add_one_le_exp (h ^ 2 / d)]
    have ratio_eq : Real.sqrt (2 * Real.pi * (d + h ^ 2)) / Real.sqrt (2 * Real.pi * d) =
        Real.sqrt ((d + h ^ 2) / d) := by
      rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * (d + h ^ 2))]
      congr 1
      field_simp [Real.pi_ne_zero]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ sD).mpr
    rw [mul_comm, ← div_eq_mul_inv, ratio_eq]
    exact hsqrt
  have hab : -(h / 2) ≤ h / 2 := by linarith
  have cmp (u : ℝ) (hu : u ∈ Icc (-(h / 2)) (h / 2)) :
      (dens d (x + u) + dens d (x - u)) / 2 ≤
        Real.exp (h ^ 2 / (2 * d)) * dens (d + h ^ 2) x := by
    rw [dens_average_eq hd x u, dens_eq hd x, dens_eq hD x]
    have hu2 : u ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity : 0 ≤ h / 2)]
      exact abs_le.mpr hu)
    have huD : u ^ 2 * (d + h ^ 2) ≤ d * h ^ 2 := calc
      _ ≤ (h / 2) ^ 2 * (2 * d) :=
        mul_le_mul hu2 hD2 hD.le (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg hd.le (sq_nonneg h)]
    have frac : 1 / (d + h ^ 2) ≤ (d - u ^ 2) / d ^ 2 := by
      apply (div_le_div_iff₀ hD (sq_pos_of_pos hd)).mpr
      nlinarith only [huD]
    have expo : -x ^ 2 / (2 * d) + -(u ^ 2) / (2 * d) + (x * u / d) ^ 2 / 2 ≤
        -x ^ 2 / (2 * (d + h ^ 2)) := by
      have he := mul_le_mul_of_nonpos_left frac
        (neg_nonpos.mpr (div_nonneg (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)))
      have aux : -(x ^ 2 / 2) * ((d - u ^ 2) / d ^ 2) =
          -x ^ 2 / (2 * d) + (x * u / d) ^ 2 / 2 := by field_simp; ring
      rw [aux, show -(x ^ 2 / 2) * (1 / (d + h ^ 2)) =
        -x ^ 2 / (2 * (d + h ^ 2)) by field_simp [hD.ne']] at he
      linarith only [he, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
        (show (0 : ℝ) ≤ 2 * d by positivity)]
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * d))⁻¹ *
          Real.exp (-x ^ 2 / (2 * d) + -(u ^ 2) / (2 * d) + (x * u / d) ^ 2 / 2) := by
        simp only [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul hratio (Real.exp_le_exp.mpr expo) (Real.exp_pos _).le (by positivity)
  have hi : IntervalIntegrable (fun u => (dens d (x + u) + dens d (x - u)) / 2)
      volume (-(h / 2)) (h / 2) :=
    (((dens_continuous hd).comp (continuous_const.add continuous_id)).add
      ((dens_continuous hd).comp (continuous_const.sub continuous_id))).div_const _
      |>.intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const cmp
  rw [intervalIntegral.integral_const, smul_eq_mul, show h / 2 - -(h / 2) = h by ring,
    ← centered_cell_average hd x] at bound
  exact bound.trans_eq (by ring)


private lemma mass_eq_dens_cell {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (j : ℤ) :
    mass d h j = ENNReal.ofReal (∫ z in (h * j - h / 2)..(h * j + h / 2), dens d z) := by
  rw [mass, migrationLaw, Measure.map_apply (jumpIndex_measurable h) (measurableSet_singleton j)]
  have cell : gaussianJumpIndex h ⁻¹' {j} = Ico (h * j - h / 2) (h * j + h / 2) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, gaussianJumpIndex, Int.floor_eq_iff, mem_Ico]
    have e : z / h * h = z := div_mul_cancel₀ z hh.ne'
    constructor
    · rintro ⟨h1, h2⟩
      have a : (j : ℝ) - 1 / 2 ≤ z / h := by linarith
      have b : z / h < (j : ℝ) + 1 / 2 := by linarith
      rw [le_div_iff₀ hh] at a
      rw [div_lt_iff₀ hh] at b
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have a : (j : ℝ) - 1 / 2 ≤ z / h := by rw [le_div_iff₀ hh]; nlinarith
      have b : z / h < (j : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hh]; nlinarith
      constructor <;> linarith
  rw [cell, gaussianReal_apply_eq_integral _ (Real.toNNReal_pos.mpr hd).ne',
    intervalIntegral.integral_of_le (by linarith : h * j - h / 2 ≤ h * j + h / 2),
    integral_Ico_eq_integral_Ioc]
  rfl

private lemma dens_lattice_sum {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (x : ℝ) :
    (∑' j : ℤ, ENNReal.ofReal (h * dens d (h * j + x))) ≤
        ENNReal.ofReal (Real.exp (h ^ 2 / (8 * d))) := by
  let f := gaussianPDFReal (-x) d.toNNReal
  have hf (z : ℝ) : f z = dens d (z + x) := by simp [f, dens, gaussianPDFReal]
  let cell (j : ℤ) := Ico (h * j - h / 2) (h * j + h / 2)
  have fi : Integrable f := integrable_gaussianPDFReal _ _
  obtain ⟨cover, disj⟩ := cells_union hh
  have sums : HasSum (fun j : ℤ => ∫ z in cell j, f z) 1 := by
    have has := hasSum_integral_iUnion (μ := volume) (s := cell) (f := f)
      (fun _ => measurableSet_Ico) disj fi.integrableOn
    rw [show (⋃ j, cell j) = univ from cover, setIntegral_univ,
      integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hd).ne'] at has
    exact has
  let e := Real.exp (h ^ 2 / (8 * d))
  have hge (j : ℤ) : 0 ≤ e * (∫ z in cell j, f z) :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg (gaussianPDFReal_nonneg _ _))
  have point (j : ℤ) : h * dens d (h * j + x) ≤ e * (∫ z in cell j, f z) := by
    have cmp := dens_cell_lower hd hh (h * j + x)
    have hab : h * (j : ℝ) - h / 2 ≤ h * j + h / 2 := by linarith
    rw [show (∫ z in cell j, f z) = ∫ z in (h * j - h / 2)..(h * j + h / 2), f z by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_Ico_eq_integral_Ioc]
    simp_rw [hf]
    rw [intervalIntegral.integral_comp_add_right,
      show h * (j : ℝ) - h / 2 + x = h * j + x - h / 2 by ring,
      show h * (j : ℝ) + h / 2 + x = h * j + x + h / 2 by ring]
    exact cmp
  calc
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (e * (∫ z in cell j, f z)) :=
      ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (point j))
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg hge (sums.mul_left e).summable,
      (sums.mul_left e).tsum_eq, mul_one]

private lemma dens_product {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (x y : ℝ) :
    dens v x * dens w (y - x) =
      dens (v + w) y * dens (v * w / (v + w)) (x - v * y / (v + w)) := by
  have hs : 0 < v + w := add_pos hv hw
  have ht : 0 < v * w / (v + w) := div_pos (mul_pos hv hw) hs
  rw [dens_eq hv, dens_eq hw, dens_eq hs, dens_eq ht]
  have expo : -x ^ 2 / (2 * v) + -(y - x) ^ 2 / (2 * w) =
      -y ^ 2 / (2 * (v + w)) + -(x - v * y / (v + w)) ^ 2 / (2 * (v * w / (v + w))) := by
    field_simp [hv.ne', hw.ne', hs.ne']; ring
  have norm : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v + w)))⁻¹ *
      (Real.sqrt (2 * Real.pi * (v * w / (v + w))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * v),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (v + w))]
    congr 2
    field_simp [hs.ne']
  calc
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹ *
        Real.exp (-x ^ 2 / (2 * v) + -(y - x) ^ 2 / (2 * w)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [norm, expo, Real.exp_add]; ring

private lemma mass_density_bound {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hh2 : h ^ 2 ≤ d)
    (j : ℤ) :
    mass d h j ≤ ENNReal.ofReal (Real.exp (h ^ 2 / (2 * d)) * (h * dens (d + h ^ 2) (h * j))) := by
  rw [mass_eq_dens_cell hd hh]
  exact ENNReal.ofReal_le_ofReal (dens_cell_upper hd hh hh2 _)

private lemma dens_step {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hh2 : h ^ 2 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    let D := d + h ^ 2
    (∑' i : ℤ, ENNReal.ofReal (h * dens (n * D) (h * i)) * mass d h (j - i)) ≤
      ENNReal.ofReal (Real.exp (h ^ 2 / d)) * ENNReal.ofReal (h * dens ((n + 1 : ℕ) * D) (h * j)) := by
  dsimp only
  set D := d + h ^ 2
  have Dpos : 0 < D := by dsimp [D]; positivity
  have Dge : d ≤ D := le_add_of_nonneg_right (sq_nonneg h)
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have vpos : 0 < (n : ℝ) * D := mul_pos (zero_lt_one.trans_le nR) Dpos
  let v := (n : ℝ) * D
  let V := v * D / (v + D)
  have Vpos : 0 < V := div_pos (mul_pos vpos Dpos) (add_pos vpos Dpos)
  have Vlow : d / 2 ≤ V := by
    have hmin : D ≤ v := by
      dsimp [v]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right nR Dpos.le
    have vle : (v + D) ≤ 2 * v := by linarith
    apply (le_div_iff₀ (add_pos vpos Dpos)).mpr
    calc
      _ ≤ (d / 2) * (2 * v) := mul_le_mul_of_nonneg_left vle (by positivity)
      _ = v * d := by ring
      _ ≤ v * D := mul_le_mul_of_nonneg_left Dge vpos.le
  let A := Real.exp (h ^ 2 / (2 * d))
  let B := h * dens ((n + 1 : ℕ) * D) (h * j)
  let x := -(v * (h * (j : ℝ)) / (v + D))
  have hnD : v + D = (n + 1 : ℕ) * D := by dsimp [v]; push_cast; ring
  have eq (i : ℤ) : (h * dens v (h * i)) *
      (A * (h * dens D (h * (j - i : ℤ)))) = (A * B) * (h * dens V (h * i + x)) := by
    have prod := dens_product vpos Dpos (h * (i : ℝ)) (h * (j : ℝ))
    change dens v (h * i) * dens D (h * (j : ℝ) - h * i) =
      dens (v + D) (h * j) * dens V (h * i - v * (h * j) / (v + D)) at prod
    rw [show h * (j : ℝ) - h * i = h * (j - i : ℤ) by push_cast; ring,
      show h * (i : ℝ) - v * (h * j) / (v + D) = h * i + x by dsimp [x]; ring,
      hnD] at prod
    dsimp only [B]
    calc
      _ = A * h * h * (dens v (h * i) * dens D (h * (j - i : ℤ))) := by ring
      _ = _ := by rw [prod]; ring
  have Ann : 0 ≤ A := (Real.exp_pos _).le
  have Bnn : 0 ≤ B := mul_nonneg hh.le (dens_nonneg _)
  calc
    _ ≤ ∑' i : ℤ, ENNReal.ofReal (A * B) * ENNReal.ofReal (h * dens V (h * i + x)) := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      refine (mul_le_mul_right (mass_density_bound hd hh hh2 (j - i)) _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hh.le (dens_nonneg _)), eq,
        ENNReal.ofReal_mul (mul_nonneg Ann Bnn)]
    _ ≤ ENNReal.ofReal (A * B) * ENNReal.ofReal (Real.exp (h ^ 2 / (8 * V))) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (dens_lattice_sum Vpos hh x) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg Ann Bnn),
        ← ENNReal.ofReal_mul (Real.exp_pos (h ^ 2 / d)).le]
      apply ENNReal.ofReal_le_ofReal
      have gain : h ^ 2 / (8 * V) ≤ h ^ 2 / (4 * d) :=
        div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
      have expo : h ^ 2 / (2 * d) + h ^ 2 / (8 * V) ≤ h ^ 2 / d := by
        rw [show h ^ 2 / d = h ^ 2 / (2 * d) + 2 * (h ^ 2 / (4 * d)) by ring]
        linarith only [gain, div_nonneg (sq_nonneg h) (show 0 ≤ 4 * d by positivity)]
      calc
        _ = Real.exp (h ^ 2 / (2 * d) + h ^ 2 / (8 * V)) * B := by
          dsimp [A]
          rw [Real.exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr expo) Bnn

/-- A Gaussian envelope for the point probabilities of the rounded walk. -/
theorem rounded_gaussian_conv_density {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hh2 : h ^ 2 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    conv d h n j ≤ (ENNReal.ofReal (Real.exp (h ^ 2 / d))) ^ n *
      ENNReal.ofReal (h * dens (n * (d + h ^ 2)) (h * j)) := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    simp only [conv, Nat.cast_one, one_mul, pow_one]
    rw [tsum_eq_single 0]
    · simp only [ite_true, sub_zero, one_mul]
      refine (mass_density_bound hd hh hh2 j).trans ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos (h ^ 2 / (2 * d))).le]
      apply mul_le_mul_left
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [show h ^ 2 / d = 2 * (h ^ 2 / (2 * d)) by ring]
      linarith only [show 0 ≤ h ^ 2 / (2 * d) by positivity]
    · intro b hb
      simp [hb]
  | succ n hn ih =>
    rw [conv]
    calc
      _ ≤ ∑' i : ℤ, (ENNReal.ofReal (Real.exp (h ^ 2 / d))) ^ n *
          (ENNReal.ofReal (h * dens (n * (d + h ^ 2)) (h * i)) * mass d h (j - i)) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← mul_assoc]
        exact mul_le_mul_left (ih i) _
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, pow_succ (ENNReal.ofReal (Real.exp (h ^ 2 / d))) n, mul_assoc]
        exact mul_le_mul_right (dens_step hd hh hh2 hn j) _

/-- The time range needed for one occupation estimate has a uniform local mass bound. -/
theorem rounded_gaussian_conv_point_bound {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hhd : h ≤ d) (hh2 : h ^ 2 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (horizon : (n : ℝ) * d ≤ 2) (j : ℤ) :
    conv d h n j ≤ ENNReal.ofReal (Real.exp 2 * h / Real.sqrt (n * d)) := by
  have nR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have v : 0 < (n : ℝ) * (d + h ^ 2) := by positivity
  refine (rounded_gaussian_conv_density hd hh hh2 hn j).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos (h ^ 2 / d)).le, ← Real.exp_nat_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, dens_eq v]
  apply ENNReal.ofReal_le_ofReal
  have diff : h ^ 2 / d ≤ d := (div_le_iff₀ hd).mpr (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhd) (add_nonneg hh.le hd.le)])
  have expo : Real.exp ((n : ℝ) * (h ^ 2 / d)) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left diff nR.le).trans horizon)
  have bump : Real.exp (-(h * (j : ℝ)) ^ 2 / (2 * (n * (d + h ^ 2)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have inv : (Real.sqrt (2 * Real.pi * (n * (d + h ^ 2))))⁻¹ ≤ (Real.sqrt (n * d))⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply Real.sqrt_le_sqrt
    have pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg h)) nR.le).trans ?_
    exact le_mul_of_one_le_left v.le pi
  calc
    _ ≤ Real.exp 2 * (h * ((Real.sqrt (n * d))⁻¹ * 1)) := by
      apply mul_le_mul expo
      · exact mul_le_mul_of_nonneg_left (mul_le_mul inv bump (Real.exp_pos _).le (by positivity)) hh.le
      · positivity
      · positivity
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]


private lemma sum_inverse_sqrt_blocks {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (∑ i ∈ Finset.range N, (Real.sqrt ((i + 1 : ℕ) * d))⁻¹) ≤
      (2 / d) * Real.sqrt (N * d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    set x := Real.sqrt (N * d)
    set y := Real.sqrt ((N + 1 : ℕ) * d)
    have xn : 0 ≤ x := Real.sqrt_nonneg _
    have yp : 0 < y := Real.sqrt_pos_of_pos (by positivity)
    have xle : x ≤ y := Real.sqrt_le_sqrt (by push_cast; nlinarith)
    have sq : y ^ 2 - x ^ 2 = d := by
      rw [show y ^ 2 = (N + 1 : ℕ) * d from Real.sq_sqrt (by positivity),
        show x ^ 2 = N * d from Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have step : y⁻¹ ≤ (2 / d) * (y - x) := by
      have hprod := mul_nonneg (sub_nonneg.mpr xle) (sub_nonneg.mpr xle)
      have cb : d ≤ 2 * y * (y - x) := by nlinarith only [sq, hprod]
      rw [← one_div, div_mul_eq_mul_div]
      exact (div_le_div_iff₀ yp hd).mpr (by linarith only [cb])
    linarith only [ih, step]

/-- Uniform expected visit count, for all starting sites up to a fixed microscopic horizon. -/
theorem rounded_gaussian_visit_sum {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hhd : h ≤ d) (hh2 : h ^ 2 ≤ d) {N : ℕ} (horizon : (N : ℝ) * d ≤ 2)
    (J : Finset ℤ) (x : ℤ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ J, conv d h (i + 1) (j - x)) ≤
      ENNReal.ofReal (4 * Real.exp 2 * J.card * h / d) := by
  let A := Real.exp 2 * J.card * h
  have Ann : 0 ≤ A := by dsimp [A]; positivity
  have bound (i : ℕ) (hi : i ∈ Finset.range N) :
      (∑ j ∈ J, conv d h (i + 1) (j - x)) ≤
        ENNReal.ofReal (A * (Real.sqrt ((i + 1 : ℕ) * d))⁻¹) := by
    have ir : ((i + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (show i + 1 ≤ N from Finset.mem_range.mp hi)
    have ih := (mul_le_mul_of_nonneg_right ir hd.le).trans horizon
    have nn : 0 ≤ Real.exp 2 * h / Real.sqrt ((i + 1 : ℕ) * d) := by positivity
    calc
      _ ≤ ∑ j ∈ J, ENNReal.ofReal (Real.exp 2 * h / Real.sqrt ((i + 1 : ℕ) * d)) :=
        Finset.sum_le_sum fun j _ => rounded_gaussian_conv_point_bound hd hh hhd hh2 (by omega) ih (j - x)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn), Finset.sum_const, nsmul_eq_mul]
        congr 1
        dsimp [A]
        ring
  calc
    _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (A * (Real.sqrt ((i + 1 : ℕ) * d))⁻¹) :=
      Finset.sum_le_sum bound
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      have hs : Real.sqrt (N * d) ≤ 2 := by
        apply (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
        linarith only [horizon]
      calc
        _ ≤ A * ((2 / d) * Real.sqrt (N * d)) :=
          mul_le_mul_of_nonneg_left (sum_inverse_sqrt_blocks hd N) Ann
        _ ≤ A * ((2 / d) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) Ann
        _ = _ := by dsimp [A]; ring


/-- Expected product of the weights \(1+v\,1_J\) at the next N positions. -/
def positiveVisitMoment (d h : ℝ) (J : Finset ℤ) (v : ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0, _ => 1
  | N + 1, x => ∑' j : ℤ, mass d h (j - x) *
    (1 + if j ∈ J then v else 0) * positiveVisitMoment d h J v N j

private lemma conv_succ_left (d h : ℝ) (n : ℕ) (j x : ℤ) :
    (∑' k : ℤ, mass d h (k - x) * conv d h n (j - k)) = conv d h (n + 1) (j - x) := by
  rw [← (Equiv.subLeft j).tsum_eq (fun k : ℤ => mass d h (k - x) * conv d h n (j - k)), conv]
  apply tsum_congr
  intro k
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [show j - k - x = j - x - k by ring, mul_comm]

private lemma positiveVisitMoment_eq (d h : ℝ) (J : Finset ℤ) (v : ℝ≥0∞) (N : ℕ) (x : ℤ) :
    positiveVisitMoment d h J v N x =
      1 + ∑ i ∈ Finset.range N, ∑ j ∈ J,
        (conv d h (i + 1) (j - x) * positiveVisitMoment d h J v (N - (i + 1)) j) * v := by
  induction N generalizing x with
  | zero => simp [positiveVisitMoment]
  | succ N ih =>
    let F := positiveVisitMoment d h J v
    change (∑' j : ℤ, mass d h (j - x) * (1 + if j ∈ J then v else 0) * F N j) =
      1 + ∑ i ∈ Finset.range (N + 1), ∑ j ∈ J,
        (conv d h (i + 1) (j - x) * F ((N + 1) - (i + 1)) j) * v
    have split (j : ℤ) : mass d h (j - x) * (1 + if j ∈ J then v else 0) * F N j =
      mass d h (j - x) * F N j +
        if j ∈ J then (mass d h (j - x) * F N j) * v else 0 := by
      by_cases hj : j ∈ J
      · simp only [if_pos hj]
        ring
      · simp only [if_neg hj, add_zero, mul_one]
    simp only [split, ENNReal.tsum_add]
    have normal : (∑' j : ℤ, mass d h (j - x) * F N j) =
        1 + ∑ i ∈ Finset.range N, ∑ j ∈ J,
          (conv d h (i + 2) (j - x) * F (N - (i + 1)) j) * v := by
      change (∑' j : ℤ, mass d h (j - x) * positiveVisitMoment d h J v N j) = _
      simp_rw [ih, mul_add, mul_one, Finset.mul_sum, ← mul_assoc]
      rw [ENNReal.tsum_add, ← tsum_mass d h, tsum_shift]
      congr 1
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, conv_succ_left]
    have bonus : (∑' j : ℤ, if j ∈ J then (mass d h (j - x) * F N j) * v else 0) =
        ∑ j ∈ J, (mass d h (j - x) * F N j) * v := by
      rw [tsum_eq_sum (s := J) (fun j hj => if_neg hj)]
      exact Finset.sum_congr rfl fun j hj => if_pos hj
    have one_step (k : ℤ) : conv d h 1 k = mass d h k := by
      simp only [conv]
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        simp [hj]
    rw [normal, bonus, Finset.sum_range_succ', ← add_assoc]
    simp only [one_step, zero_add, add_tsub_add_eq_tsub_right, Nat.add_sub_cancel, Nat.add_assoc]

/-- The exponential occupation moment on a microscopic block is at most two. -/
theorem positiveVisitMoment_le_two {d h : ℝ} (J : Finset ℤ) (N₀ : ℕ) (B v : ℝ≥0∞)
    (hv : v * B ≤ (2 : ℝ≥0∞)⁻¹)
    (visits : ∀ N ≤ N₀, ∀ x : ℤ,
      (∑ i ∈ Finset.range N, ∑ j ∈ J, conv d h (i + 1) (j - x)) ≤ B)
    (N : ℕ) (hN : N ≤ N₀) (x : ℤ) :
    positiveVisitMoment d h J v N x ≤ 2 := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    rw [positiveVisitMoment_eq]
    calc
      _ ≤ 1 + ∑ i ∈ Finset.range N, ∑ j ∈ J, (conv d h (i + 1) (j - x) * 2) * v := by
        apply add_le_add_right
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
        have hlt : N - (i + 1) < N := by
          have := Finset.mem_range.mp hi
          omega
        exact mul_le_mul_left (mul_le_mul_right (ih _ hlt (hlt.le.trans hN) j) _) _
      _ = 1 + (∑ i ∈ Finset.range N, ∑ j ∈ J, conv d h (i + 1) (j - x)) * (2 * v) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ ≤ 1 + B * (2 * v) := add_le_add_right (mul_le_mul_left (visits N hN x) _) _
      _ ≤ _ := by
        rw [show B * (2 * v) = (v * B) * 2 by ring]
        have half : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
        simpa only [half, one_add_one_eq_two] using
          add_le_add_right (mul_le_mul_left hv (2 : ℝ≥0∞)) 1


/-- The lattice sites in the microscopic interval [-ad,ad]. -/
def centeredBandSites (d h a : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊a * d / h⌋) ⌊a * d / h⌋

theorem mem_centeredBandSites {d h a : ℝ} (hh : 0 < h) (j : ℤ) :
    j ∈ centeredBandSites d h a ↔ |h * (j : ℝ)| ≤ a * d := by
  rw [centeredBandSites, Finset.mem_Icc, abs_le]
  have lower : -⌊a * d / h⌋ ≤ j ↔ -(a * d) ≤ h * (j : ℝ) := by
    rw [← neg_le_neg_iff, neg_neg, Int.le_floor]
    push_cast
    rw [le_div_iff₀ hh]
    constructor <;> intro bound <;> linarith
  have upper : j ≤ ⌊a * d / h⌋ ↔ h * (j : ℝ) ≤ a * d := by
    rw [Int.le_floor, le_div_iff₀ hh]
    rw [mul_comm h]
  exact and_congr lower upper

private lemma centeredBandSites_card_mul {d h a : ℝ} (hd : 0 < d) (hh : 0 < h) (ha : 0 ≤ a) :
    ((centeredBandSites d h a).card : ℝ) * h ≤ 2 * a * d + h := by
  let k := ⌊a * d / h⌋
  have k0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have cardZ : (((centeredBandSites d h a).card : ℕ) : ℤ) = k + 1 - (-k) :=
    Int.card_Icc_of_le (-k) k (by omega)
  have cardR : ((centeredBandSites d h a).card : ℝ) = (k : ℝ) + 1 - -(k : ℝ) := by
    exact_mod_cast cardZ
  rw [cardR]
  have hk : (k : ℝ) * h ≤ a * d := (le_div_iff₀ hh).mp (Int.floor_le (a * d / h))
  linarith only [hk]

/-- The short-window exponential occupation bound for the thin band. -/
theorem centeredBandVisitMoment_le_two {d h a : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h) (hhd : h ≤ d) (ha : 0 ≤ a)
    {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    (x : ℤ) :
    positiveVisitMoment d h (centeredBandSites d h a) v N x ≤ 2 := by
  have hsq : h ^ 2 ≤ d := by
    have hn : h ^ 2 ≤ h * 1 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hhd.trans hd1) hh.le
    linarith only [hn, hhd]
  refine positiveVisitMoment_le_two _ N _ v hv ?_ N le_rfl x
  intro n hn z
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  have micro := (mul_le_mul_of_nonneg_right hnr hd.le).trans horizon
  refine (rounded_gaussian_visit_sum hd hh hhd hsq micro _ z).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (4 * Real.exp 2), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ hd).mpr
  rw [add_mul, div_mul_cancel₀ _ hd.ne']
  exact centeredBandSites_card_mul hd hh ha


private lemma positiveVisitMoment_add_le {d h : ℝ} {J : Finset ℤ} {v B : ℝ≥0∞} {n : ℕ}
    (bound : ∀ z, positiveVisitMoment d h J v n z ≤ B) (m : ℕ) (x : ℤ) :
    positiveVisitMoment d h J v (m + n) x ≤ positiveVisitMoment d h J v m x * B := by
  induction m generalizing x with
  | zero => simpa [positiveVisitMoment] using bound x
  | succ m ih =>
    rw [Nat.succ_add, positiveVisitMoment, positiveVisitMoment, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun j => by
      rw [mul_assoc (mass d h (j - x) * (1 + if j ∈ J then v else 0))]
      exact mul_le_mul_right (ih j) _

private lemma positiveVisitMoment_pow_le {d h : ℝ} {J : Finset ℤ} {v : ℝ≥0∞} {N : ℕ}
    (bound : ∀ n ≤ N, ∀ z, positiveVisitMoment d h J v n z ≤ 2)
    (k n : ℕ) (hn : n ≤ k * N) (x : ℤ) :
    positiveVisitMoment d h J v n x ≤ (2 : ℝ≥0∞) ^ k := by
  induction k generalizing n x with
  | zero =>
    have nz : n = 0 := by simpa using hn
    simp [nz, positiveVisitMoment]
  | succ k ih =>
    let m := min n N
    have mh : m ≤ n := min_le_left _ _
    have lim : n - m ≤ k * N := by
      rw [Nat.succ_mul] at hn
      rcases le_total n N with h | h
      · dsimp [m]
        simp [min_eq_left h]
      · dsimp [m]
        rw [min_eq_right h]
        omega
    calc
      _ = positiveVisitMoment d h J v (m + (n - m)) x := by rw [Nat.add_sub_of_le mh]
      _ ≤ positiveVisitMoment d h J v m x * (2 : ℝ≥0∞) ^ k :=
        positiveVisitMoment_add_le (ih _ lim) m x
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_left (bound m (min_le_right _ _) x) _

/-- Occupation moment over an arbitrary number of steps, including the initial site.
Splitting the positive times into short blocks gives one factor two per block. -/
theorem centeredBandVisitMoment_block_bound {d h a : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h) (hhd : h ≤ d) (ha : 0 ≤ a)
    {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    (k n : ℕ) (hn : n ≤ k * N) (x : ℤ) :
    (1 + if x ∈ centeredBandSites d h a then v else 0) *
      positiveVisitMoment d h (centeredBandSites d h a) v n x ≤ (1 + v) * 2 ^ k := by
  have blocks : ∀ m ≤ N, ∀ z, positiveVisitMoment d h (centeredBandSites d h a) v m z ≤ 2 := by
    intro m hm z
    have hmR : (m : ℝ) ≤ N := by exact_mod_cast hm
    exact centeredBandVisitMoment_le_two hd hd1 hh hhd ha
      ((mul_le_mul_of_nonneg_right hmR hd.le).trans horizon) v hv z
  apply (mul_le_mul_right (positiveVisitMoment_pow_le blocks k n hn x) _).trans
  apply mul_le_mul_left
  by_cases hx : x ∈ centeredBandSites d h a
  · simp [hx]
  · simp only [if_neg hx, add_zero]
    exact le_self_add


private lemma lintegral_jump_back (d h : ℝ) (j : ℤ) (f : ℤ → ℝ≥0∞) :
    (∫⁻ k, f (j - k) ∂migrationLaw d h) = ∑' i : ℤ, f i * mass d h (j - i) := by
  rw [lintegral_migration, ← (Equiv.subLeft j).tsum_eq (fun i : ℤ => f i * mass d h (j - i))]
  exact tsum_congr fun k => by simp only [Equiv.subLeft_apply, sub_sub_cancel]

private lemma jump_sum_holder (d h : ℝ) (j : ℤ) {p q : ℝ} (hpq : p.HolderConjugate q)
    (A B : ℤ → ℝ≥0∞) :
    (∑' i : ℤ, A i ^ (1 / p) * B i ^ (1 / q) * mass d h (j - i)) ≤
      (∑' i : ℤ, A i * mass d h (j - i)) ^ (1 / p) *
      (∑' i : ℤ, B i * mass d h (j - i)) ^ (1 / q) := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (migrationLaw d h) hpq
    (f := fun i : ℤ => A (j - i) ^ (1 / p)) (g := fun i : ℤ => B (j - i) ^ (1 / q))
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne',
    one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one] at H
  rw [lintegral_jump_back d h j (fun i => A i ^ (1 / p) * B i ^ (1 / q)),
    lintegral_jump_back d h j A, lintegral_jump_back d h j B] at H
  exact H

/-- Hölder's inequality for the full first-moment recursion.
A time-dependent birth multiplier can be handled by the second factor. -/
theorem lin_mul_le_holder (d h : ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    (A B : ℕ → ℤ → ℝ≥0∞) (f g : ℤ → ℝ≥0∞) (n : ℕ) (j : ℤ) :
    lin d h (fun k i => A k i * B k i) (fun i => f i * g i) n j ≤
      lin d h (fun k i => A k i ^ p) (fun i => f i ^ p) n j ^ (1 / p) *
      lin d h (fun k i => B k i ^ q) (fun i => g i ^ q) n j ^ (1 / q) := by
  have cancel (z : ℝ≥0∞) (s : ℝ) (hs : 0 < s) : (z ^ s) ^ (1 / s) = z := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]
  induction n generalizing j with
  | zero => simp only [lin, cancel _ _ hpq.pos, cancel _ _ hpq.symm.pos, le_rfl]
  | succ n ih =>
    let u (i : ℤ) := lin d h (fun k i => A k i ^ p) (fun i => f i ^ p) n i
    let v (i : ℤ) := lin d h (fun k i => B k i ^ q) (fun i => g i ^ q) n i
    rw [lin, lin, lin]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
      (jump_sum_holder d h j hpq (fun i => u i * A n i ^ p) (fun i => v i * B n i ^ q))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpq.pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpq.symm.pos.le),
      cancel _ _ hpq.pos, cancel _ _ hpq.symm.pos]
    calc
      _ ≤ (u i ^ (1 / p) * v i ^ (1 / q)) * (A n i * B n i) * mass d h (j - i) :=
        mul_le_mul_left (mul_le_mul_left (ih i) _) _
      _ = _ := by ring


private lemma lin_static_succ (d h : ℝ) (w f : ℤ → ℝ≥0∞) (n : ℕ) (j : ℤ) :
    lin d h (fun _ => w) f (n + 1) j =
      lin d h (fun _ => w) (lin d h (fun _ => w) f 1) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change (∑' i : ℤ, lin d h (fun _ => w) f (n + 1) i * w i * mass d h (j - i)) =
      ∑' i : ℤ, lin d h (fun _ => w) (lin d h (fun _ => w) f 1) n i * w i * mass d h (j - i)
    exact tsum_congr fun i => by rw [ih]

private lemma lin_visit_total (d h : ℝ) (J : Finset ℤ) (v : ℝ≥0∞) (n : ℕ) (x : ℤ) :
    let w (i : ℤ) := 1 + if i ∈ J then v else 0
    (∑' j : ℤ, lin d h (fun _ => w) (delta x) (n + 1) j) =
      w x * positiveVisitMoment d h J v n x := by
  let w (i : ℤ) := 1 + if i ∈ J then v else 0
  change (∑' j : ℤ, lin d h (fun _ => w) (delta x) (n + 1) j) =
    w x * positiveVisitMoment d h J v n x
  have step (x j : ℤ) : lin d h (fun _ => w) (delta x) 1 j =
      w x * mass d h (j - x) := by
    simp only [lin]
    rw [tsum_eq_single x]
    · simp [delta]
    · intro y hy
      simp [delta, hy]
  induction n generalizing x with
  | zero =>
    simp only [step, positiveVisitMoment, mul_one, ENNReal.tsum_mul_left, tsum_shift, tsum_mass]
  | succ n ih =>
    calc
      _ = ∑' j : ℤ, ∑' y : ℤ,
          (w x * mass d h (y - x)) * lin d h (fun _ => w) (delta y) (n + 1) j := by
        apply tsum_congr
        intro j
        rw [lin_static_succ d h w (delta x) (n + 1),
          lin_superpose d h (fun _ => w) (lin d h (fun _ => w) (delta x) 1) (n + 1) j]
        simp only [step]
      _ = ∑' y : ℤ, (w x * mass d h (y - x)) *
          (∑' j : ℤ, lin d h (fun _ => w) (delta y) (n + 1) j) := by
        rw [ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
      _ = _ := by
        simp_rw [ih]
        rw [positiveVisitMoment, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by dsimp [w]; ring

/-- The occupation estimate bounds the sum of the first-moment kernel with
a birth multiplier supported on the narrow strip. -/
theorem lin_centeredBand_total_le {d h a : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h) (hhd : h ≤ d) (ha : 0 ≤ a)
    {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    (k n : ℕ) (hn : n ≤ k * N) (x : ℤ) :
    (∑' j : ℤ, lin d h (fun _ i => 1 + if i ∈ centeredBandSites d h a then v else 0)
      (delta x) (n + 1) j) ≤ (1 + v) * 2 ^ k := by
  rw [lin_visit_total]
  exact centeredBandVisitMoment_block_bound hd hd1 hh hhd ha horizon v hv k n hn x


/-- Hölder bound for one endpoint, with the narrow-strip multiplier in the
occupation factor and any time-dependent baseline in the other factor. -/
theorem lin_centeredBand_holder {d h a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h)
    (hhd : h ≤ d) (ha : 0 ≤ a) {N : ℕ} (horizon : (N : ℝ) * d ≤ 2) (v : ℝ≥0∞)
    (hv : v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (m : ℕ → ℤ → ℝ≥0∞) (u : ℤ → ℝ≥0∞)
    (hu : ∀ i, u i ^ q = 1 + if i ∈ centeredBandSites d h a then v else 0)
    (k n : ℕ) (hn : n ≤ k * N) (x j : ℤ) :
    lin d h (fun t i => m t i * u i) (delta x) (n + 1) j ≤
      lin d h (fun t i => m t i ^ p) (delta x) (n + 1) j ^ (1 / p) *
      ((1 + v) * 2 ^ k) ^ (1 / q) := by
  have delta_mul : (fun i => delta x i * delta x i) = delta x := by
    funext i
    by_cases hix : i = x <;> simp [delta, hix]
  have delta_pow (s : ℝ) (hs : 0 < s) : (fun i => delta x i ^ s) = delta x := by
    funext i
    by_cases hix : i = x <;> simp [delta, hix, ENNReal.zero_rpow_of_pos hs]
  have u_pow : (fun (_ : ℕ) i => u i ^ q) =
      fun _ i => 1 + if i ∈ centeredBandSites d h a then v else 0 := by
    funext t i
    exact hu i
  have holder := lin_mul_le_holder d h hpq m (fun _ => u) (delta x) (delta x) (n + 1) j
  rw [delta_mul, delta_pow p hpq.pos, delta_pow q hpq.symm.pos, u_pow] at holder
  apply holder.trans
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hpq.symm.pos.le)
  exact (ENNReal.le_tsum j).trans (lin_centeredBand_total_le hd hd1 hh hhd ha horizon v hv k n hn x)

end
end Lip2105

import CriticalScaling.Model.Statement

/-! Exponential bound for the rounded Gaussian jump, with an error quadratic in dx. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology

noncomputable section

/-- Rounding of `z` to the lattice. -/
def snap (h z : ℝ) : ℝ := h * (gaussianJumpIndex h z : ℝ)

/-- Rounding error. -/
def err (h z : ℝ) : ℝ := snap h z - z

lemma err_abs_le {h : ℝ} (hh : 0 < h) (z : ℝ) : |err h z| ≤ h / 2 := by
  have h1 := Int.floor_le (z / h + 1 / 2)
  have h2 := Int.lt_floor_add_one (z / h + 1 / 2)
  have m1 := mul_le_mul_of_nonneg_left h1 hh.le
  have m2 := mul_le_mul_of_nonneg_left h2.le hh.le
  have e : h * (z / h + 1 / 2) = z + h / 2 := by field_simp
  rw [abs_le]
  unfold err snap gaussianJumpIndex
  constructor <;> linarith

lemma jumpIndex_measurable (h : ℝ) : Measurable (gaussianJumpIndex h) := by
  unfold gaussianJumpIndex; fun_prop

lemma err_measurable (h : ℝ) : Measurable (err h) := by
  unfold err snap
  exact (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp
    (jumpIndex_measurable h)).const_mul h).sub measurable_id

/-! ### Derivatives of the Gaussian density -/

variable {d : ℝ}

def dens (d : ℝ) (z : ℝ) : ℝ := gaussianPDFReal 0 d.toNNReal z

lemma dens_eq (hd : 0 < d) (z : ℝ) :
    dens d z = (Real.sqrt (2 * Real.pi * d))⁻¹ * Real.exp (-z ^ 2 / (2 * d)) := by
  unfold dens gaussianPDFReal
  rw [Real.coe_toNNReal _ hd.le, sub_zero]

lemma dens_nonneg (z : ℝ) : 0 ≤ dens d z := gaussianPDFReal_nonneg _ _ _

lemma dens_integrable : Integrable (dens d) := integrable_gaussianPDFReal _ _

lemma dens_hasDeriv (hd : 0 < d) (z : ℝ) :
    HasDerivAt (dens d) (-(z / d) * dens d z) z := by
  have inner : HasDerivAt (fun z : ℝ => -z ^ 2 / (2 * d)) (-(z / d)) z := by
    have h := ((hasDerivAt_pow 2 z).neg).div_const (2 * d)
    refine h.congr_deriv ?_
    push_cast
    field_simp
  have h := (inner.exp).const_mul (Real.sqrt (2 * Real.pi * d))⁻¹
  have f : dens d = fun z => (Real.sqrt (2 * Real.pi * d))⁻¹ * Real.exp (-z ^ 2 / (2 * d)) :=
    funext (dens_eq hd)
  rw [f]
  refine h.congr_deriv ?_
  ring

def dens' (d z : ℝ) : ℝ := -(z / d) * dens d z

def dens'' (d z : ℝ) : ℝ := (z ^ 2 / d ^ 2 - 1 / d) * dens d z

lemma dens'_hasDeriv (hd : 0 < d) (z : ℝ) : HasDerivAt (dens' d) (dens'' d z) z := by
  have h := (((hasDerivAt_id z).div_const d).neg).mul (dens_hasDeriv hd z)
  refine h.congr_deriv ?_
  unfold dens''
  simp only [id_eq, Pi.neg_apply]
  field_simp
  ring

lemma dens_continuous (hd : 0 < d) : Continuous (dens d) :=
  continuous_iff_continuousAt.mpr fun z => (dens_hasDeriv hd z).continuousAt

lemma dens''_continuous (hd : 0 < d) : Continuous (dens'' d) :=
  (((continuous_pow 2).div_const _).sub continuous_const).mul (dens_continuous hd)

lemma sq_moment (hd : 0 < d) :
    Integrable (fun z => z ^ 2 * dens d z) ∧ (∫ z, z ^ 2 * dens d z) = d := by
  have v : d.toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hd
  have conv : ∀ z : ℝ, z ^ 2 * dens d z = gaussianPDFReal 0 d.toNNReal z • z ^ 2 := by
    intro z; simp [dens, mul_comm]
  have mem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 d.toNNReal) :=
    memLp_id_gaussianReal 2
  have int1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 d.toNNReal) := mem.integrable_sq
  have second : (∫ x, x ^ 2 ∂gaussianReal 0 d.toNNReal) = d := by
    have var := variance_fun_id_gaussianReal (μ := 0) (v := d.toNNReal)
    rw [variance_of_integral_eq_zero measurable_id'.aemeasurable
      (by simp)] at var
    rw [var, Real.coe_toNNReal _ hd.le]
  constructor
  · rw [gaussianReal_of_var_ne_zero _ v] at int1
    rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at int1
    refine int1.congr (Eventually.of_forall fun z => ?_)
    simp [conv, toReal_gaussianPDF]
  · rw [integral_gaussianReal_eq_integral_smul v] at second
    simpa only [conv] using second

lemma dens''_integrable (hd : 0 < d) : Integrable (dens'' d) := by
  have h := ((sq_moment hd).1.div_const (d ^ 2)).sub (dens_integrable.div_const d (f := dens d))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, dens'']
  ring

lemma dens''_l1 (hd : 0 < d) : (∫ z, |dens'' d z|) ≤ 2 / d := by
  have a := (sq_moment hd).1.div_const (d ^ 2)
  have b : Integrable (fun z => dens d z / d) := dens_integrable.div_const d
  have le : ∀ z, |dens'' d z| ≤ z ^ 2 * dens d z / d ^ 2 + dens d z / d := by
    intro z
    have p := dens_nonneg (d := d) z
    unfold dens''
    rw [abs_mul, abs_of_nonneg p]
    have : |z ^ 2 / d ^ 2 - 1 / d| ≤ z ^ 2 / d ^ 2 + 1 / d := by
      rw [abs_le]
      have h1 : 0 ≤ z ^ 2 / d ^ 2 := by positivity
      have h2 : 0 ≤ 1 / d := by positivity
      constructor <;> linarith
    refine le_trans (mul_le_mul_of_nonneg_right this p) (le_of_eq ?_)
    ring
  refine le_trans (integral_mono (dens''_integrable hd).abs (a.add b) le) (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add a b, integral_div, integral_div, (sq_moment hd).2]
  have one : (∫ z, dens d z) = 1 := by
    apply integral_gaussianPDFReal_eq_one
    simpa [Real.toNNReal_eq_zero, not_le] using hd
  rw [one]
  field_simp
  ring

/-! ### The mean rounding error -/

/-- On one cell, the rounding error integrates against `g` to at most
`h² / 4` times the variation of `g`. -/
lemma cell_bound {h : ℝ} (hh : 0 < h) {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : Continuous g') (j : ℤ) :
    |∫ z in Ico (h * j - h / 2) (h * j + h / 2), err h z * g z|
      ≤ h ^ 2 / 4 * ∫ z in Ico (h * j - h / 2) (h * j + h / 2), |g' z| := by
  set a := h * j - h / 2 with ha
  set b := h * j + h / 2 with hb
  set c := h * (j : ℝ) with hc
  have hab : a ≤ b := by linarith
  have gc : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  set V := ∫ z in a..b, |g' z| with hV
  have toI : ∀ f : ℝ → ℝ, (∫ z in Ico a b, f z) = ∫ z in a..b, f z := by
    intro f
    rw [intervalIntegral.integral_of_le hab, integral_Ico_eq_integral_Ioc]
  rw [toI, toI]
  have on : ∀ᵐ z : ℝ, z ∈ uIoc a b → err h z * g z = (c - z) * g z := by
    filter_upwards [Measure.ae_ne volume b] with z hz hmem
    rw [uIoc_of_le hab] at hmem
    have lt : z < b := lt_of_le_of_ne hmem.2 hz
    have fl : gaussianJumpIndex h z = j := by
      unfold gaussianJumpIndex
      rw [Int.floor_eq_iff]
      have e1 : (j : ℝ) - 1 / 2 ≤ z / h := by
        rw [le_div_iff₀ hh]
        nlinarith [hmem.1]
      have e2 : z / h < (j : ℝ) + 1 / 2 := by
        rw [div_lt_iff₀ hh]
        nlinarith
      constructor <;> linarith
    simp [err, snap, fl, hc]
  rw [intervalIntegral.integral_congr_ae on]
  have zero : (∫ z in a..b, (c - z) * g c) = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    have : (b - a) • c - (b ^ 2 - a ^ 2) / 2 = 0 := by
      rw [ha, hb, hc, smul_eq_mul]; ring
    rw [this, zero_mul]
  have i1 : IntervalIntegrable (fun z => (c - z) * g z) volume a b :=
    ((continuous_const.sub continuous_id).mul gc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => (c - z) * g c) volume a b :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  have rw1 : (∫ z in a..b, (c - z) * g z) = ∫ z in a..b, (c - z) * (g z - g c) := by
    have : (∫ z in a..b, (c - z) * (g z - g c))
        = (∫ z in a..b, (c - z) * g z) - ∫ z in a..b, (c - z) * g c := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun z _ => by ring
    rw [this, zero, sub_zero]
  rw [rw1]
  have vari : ∀ z ∈ Icc a b, |g z - g c| ≤ V := by
    intro z hz
    have cmem : c ∈ Icc a b := ⟨by linarith, by linarith⟩
    have ftc : (∫ u in c..z, g' u) = g z - g c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u)
        (hg'.intervalIntegrable _ _)
    rw [← ftc, ← Real.norm_eq_abs]
    refine le_trans intervalIntegral.norm_integral_le_integral_norm_uIoc ?_
    rw [hV, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => abs_nonneg _) ?_
    · exact (hg'.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine Eventually.of_forall fun u hu => ?_
      have hu' : u ∈ Ioc (min c z) (max c z) := hu
      exact ⟨lt_of_le_of_lt (le_min cmem.1 hz.1) hu'.1,
        le_trans hu'.2 (max_le cmem.2 hz.2)⟩
  have bnd : ‖∫ z in a..b, (c - z) * (g z - g c)‖ ≤ ∫ z in a..b, |c - z| * V := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun z hz => ?_)
      (((continuous_const.sub continuous_id).abs.mul continuous_const).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (vari z (Ioc_subset_Icc_self hz)) (abs_nonneg _)
  rw [Real.norm_eq_abs] at bnd
  refine le_trans bnd (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const]
  have absint : (∫ z in a..b, |c - z|) = h ^ 2 / 4 := by
    have cont : Continuous fun z : ℝ => |c - z| := (continuous_const.sub continuous_id).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
    have left : (∫ z in a..c, |c - z|) = ∫ z in a..c, (c - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by linarith)] at hz
      exact abs_of_nonneg (by linarith [hz.2])
    have right : (∫ z in c..b, |c - z|) = ∫ z in c..b, (z - c) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by linarith)] at hz
      show |c - z| = z - c
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [hz.1])
    rw [left, right, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id,
      integral_id]
    simp only [smul_eq_mul]
    rw [ha, hb, hc]; ring
  rw [absint]

lemma cells_union {h : ℝ} (hh : 0 < h) :
    (⋃ j : ℤ, Ico (h * j - h / 2) (h * j + h / 2)) = univ ∧
    Pairwise (Function.onFun Disjoint fun j : ℤ => Ico (h * j - h / 2) (h * j + h / 2)) := by
  have iff : ∀ (z : ℝ) (j : ℤ), z ∈ Ico (h * j - h / 2) (h * j + h / 2)
      ↔ gaussianJumpIndex h z = j := by
    intro z j
    unfold gaussianJumpIndex
    rw [Int.floor_eq_iff]
    have e : z / h * h = z := div_mul_cancel₀ z hh.ne'
    constructor
    · rintro ⟨h1, h2⟩
      have a : (j : ℝ) - 1 / 2 ≤ z / h := by rw [le_div_iff₀ hh]; nlinarith
      have b : z / h < (j : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hh]; nlinarith
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have a : (j : ℝ) - 1 / 2 ≤ z / h := by linarith
      have b : z / h < (j : ℝ) + 1 / 2 := by linarith
      rw [le_div_iff₀ hh] at a
      rw [div_lt_iff₀ hh] at b
      constructor <;> nlinarith
  constructor
  · exact eq_univ_of_forall fun z => mem_iUnion.mpr ⟨_, (iff z _).mpr rfl⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => hij ?_
    rw [← (iff z i).mp hi, (iff z j).mp hj]

lemma line_bound {h : ℝ} (hh : 0 < h) {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : Continuous g') (ig : Integrable g) (ig' : Integrable g') :
    |∫ z, err h z * g z| ≤ h ^ 2 / 4 * ∫ z, |g' z| := by
  obtain ⟨cover, disj⟩ := cells_union hh
  have ie : Integrable (fun z => err h z * g z) := by
    refine ig.bdd_mul (c := h / 2) (err_measurable h).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact err_abs_le hh z
  have s1 := hasSum_integral_iUnion (μ := volume)
    (s := fun j : ℤ => Ico (h * j - h / 2) (h * j + h / 2))
    (f := fun z => err h z * g z) (fun _ => measurableSet_Ico) disj ie.integrableOn
  have s2 := hasSum_integral_iUnion (μ := volume)
    (s := fun j : ℤ => Ico (h * j - h / 2) (h * j + h / 2))
    (f := fun z => |g' z|) (fun _ => measurableSet_Ico) disj ig'.abs.integrableOn
  rw [cover, setIntegral_univ] at s1 s2
  rw [← s1.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (s2.mul_left (h ^ 2 / 4)) fun j => ?_
  rw [Real.norm_eq_abs]
  exact cell_bound hh hg hg' j

/-- The mean rounding error of a Gaussian of mean `m`. -/
lemma mean_err {h : ℝ} (hh : 0 < h) (hd : 0 < d) (m : ℝ) :
    |∫ z, err h z ∂gaussianReal m d.toNNReal| ≤ |m| * h ^ 2 / (2 * d) := by
  have v : d.toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hd
  have shift : ∀ a z : ℝ, gaussianPDFReal a d.toNNReal z = dens d (z - a) := by
    intro a z
    simp [dens, gaussianPDFReal]
  have formula : ∀ a : ℝ, (∫ z, err h z ∂gaussianReal a d.toNNReal)
      = ∫ z, err h z * dens d (z - a) := by
    intro a
    rw [integral_gaussianReal_eq_integral_smul v]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp [shift, mul_comm])
  -- the rounding error is odd, up to a null set
  have odd : ∀ᵐ z : ℝ, err h (-z) = -err h z := by
    have countable : (range fun j : ℤ => h * j - h / 2).Countable := countable_range _
    have countable' : (range fun j : ℤ => -(h * j - h / 2)).Countable := countable_range _
    filter_upwards [countable.ae_notMem volume, countable'.ae_notMem volume] with z h1 h2
    have nonint : Int.fract (z / h + 1 / 2) ≠ 0 := by
      intro h0
      rw [Int.fract_eq_zero_iff] at h0
      obtain ⟨n, hn⟩ := h0
      refine h1 ⟨n, ?_⟩
      have : z / h = n - 1 / 2 := by linarith
      rw [div_eq_iff hh.ne'] at this
      show h * (n : ℝ) - h / 2 = z
      rw [this]; ring
    have fl : gaussianJumpIndex h (-z) = -gaussianJumpIndex h z := by
      unfold gaussianJumpIndex
      rw [Int.floor_eq_iff]
      have lo := Int.floor_le (z / h + 1 / 2)
      have hi := Int.lt_floor_add_one (z / h + 1 / 2)
      have strict : (⌊z / h + 1 / 2⌋ : ℝ) < z / h + 1 / 2 := by
        refine lt_of_le_of_ne lo fun heq => nonint ?_
        rw [Int.fract, heq, sub_self]
      push_cast
      rw [neg_div]
      constructor <;> linarith
    unfold err snap
    rw [fl]; push_cast; ring
  have intg : ∀ a : ℝ, Integrable (fun z => err h z * dens d (z - a)) := by
    intro a
    refine (dens_integrable.comp_sub_right a).bdd_mul (c := h / 2)
      (err_measurable h).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact err_abs_le hh z
  have flip : (∫ z, err h z * dens d (z - m)) = -∫ z, err h z * dens d (z + m) := by
    rw [← integral_neg_eq_self (fun z => err h z * dens d (z - m)), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [odd] with z hz
    have even : dens d (-z - m) = dens d (z + m) := by
      rw [dens_eq hd, dens_eq hd]; congr 2; ring
    rw [hz, even]; ring
  set g : ℝ → ℝ := fun z => dens d (z - m) - dens d (z + m) with hg
  set g' : ℝ → ℝ := fun z => dens' d (z - m) - dens' d (z + m) with hg'
  have double : (∫ z, err h z * g z) = 2 * ∫ z, err h z * dens d (z - m) := by
    have : (∫ z, err h z * g z)
        = (∫ z, err h z * dens d (z - m)) - ∫ z, err h z * dens d (z + m) := by
      have i2 : Integrable (fun z => err h z * dens d (z + m)) := by
        simpa [sub_neg_eq_add] using intg (-m)
      rw [← integral_sub (intg m) i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [hg, mul_sub])
    rw [this, flip]; ring
  have der : ∀ z, HasDerivAt g (g' z) z := by
    intro z
    have a := (dens_hasDeriv hd (z - m)).comp_sub_const z m
    have b := (dens_hasDeriv hd (z + m)).comp_add_const z m
    exact a.sub b
  have dc : Continuous (dens' d) :=
    continuous_iff_continuousAt.mpr fun z => (dens'_hasDeriv hd z).continuousAt
  have g'c : Continuous g' :=
    (dc.comp (continuous_id.sub continuous_const)).sub
      (dc.comp (continuous_id.add continuous_const))
  have ig : Integrable g :=
    (dens_integrable.comp_sub_right m).sub (dens_integrable.comp_add_right m)
  have dens'_int : Integrable (dens' d) := by
    have id1 : Integrable (fun x : ℝ => x) (gaussianReal 0 d.toNNReal) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [gaussianReal_of_var_ne_zero _ v] at id1
    rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at id1
    refine (id1.div_const (-d)).congr (Eventually.of_forall fun z => ?_)
    simp [dens', dens, toReal_gaussianPDF]
    ring
  have ig' : Integrable g' :=
    (dens'_int.comp_sub_right m).sub (dens'_int.comp_add_right m)
  -- total variation of g'
  have var : (∫ z, |g' z|) ≤ 2 * |m| * (2 / d) := by
    have key : ∀ z, |g' z| ≤ ∫ u in Ioc (-|m|) |m|, |dens'' d (z + u)| := by
      intro z
      have ftc : (∫ u in (-m)..m, dens'' d (z + u)) = dens' d (z + m) - dens' d (z - m) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => dens' d (z + u)) (f' := fun u => dens'' d (z + u))
          (a := -m) (b := m)
          (fun u _ => (dens'_hasDeriv hd (z + u)).comp_const_add z u)
          (((dens''_continuous hd).comp (continuous_const.add continuous_id)).intervalIntegrable
            _ _)
        simpa [sub_eq_add_neg] using this
      have : g' z = -∫ u in (-m)..m, dens'' d (z + u) := by
        rw [ftc]; simp [hg']
      rw [this, abs_neg, ← Real.norm_eq_abs]
      refine le_trans intervalIntegral.norm_integral_le_integral_norm_uIoc (le_of_eq ?_)
      have set : uIoc (-m) m = Ioc (-|m|) |m| := by
        rcases le_total 0 m with h0 | h0
        · rw [uIoc_of_le (by linarith), abs_of_nonneg h0]
        · rw [uIoc_of_ge (by linarith), abs_of_nonpos h0, neg_neg]
      rw [set]
      rfl
    have joint : Integrable (fun p : ℝ × ℝ => |dens'' d (p.1 + p.2)|)
        (volume.prod (volume.restrict (Ioc (-|m|) |m|))) := by
      have meas : AEStronglyMeasurable (fun p : ℝ × ℝ => |dens'' d (p.1 + p.2)|)
          (volume.prod (volume.restrict (Ioc (-|m|) |m|))) :=
        ((dens''_continuous hd).comp (continuous_fst.add continuous_snd)).abs.aestronglyMeasurable
      rw [integrable_prod_iff' meas]
      constructor
      · exact Eventually.of_forall fun u => ((dens''_integrable hd).comp_add_right u).abs
      · have : (fun u : ℝ => ∫ z, ‖|dens'' d (z + u)|‖) = fun _ => ∫ z, |dens'' d z| := by
          funext u
          simp only [Real.norm_eq_abs, abs_abs]
          exact integral_add_right_eq_self (fun z => |dens'' d z|) u
        rw [this]
        exact integrable_const _
    have outer : Integrable (fun z => ∫ u in Ioc (-|m|) |m|, |dens'' d (z + u)|) :=
      joint.integral_prod_left
    refine le_trans (integral_mono ig'.abs outer key) ?_
    rw [integral_integral_swap joint]
    have : ∀ u : ℝ, (∫ z, |dens'' d (z + u)|) = ∫ z, |dens'' d z| := fun u =>
      integral_add_right_eq_self (fun z => |dens'' d z|) u
    simp only [this]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [abs_nonneg m]),
      smul_eq_mul]
    have e : |m| - -|m| = 2 * |m| := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (dens''_l1 hd) (by positivity)
  have main := line_bound hh der g'c ig ig'
  rw [double, abs_mul, abs_two] at main
  rw [formula m]
  have h4 : (0 : ℝ) ≤ h ^ 2 / 4 := by positivity
  have := le_trans main (mul_le_mul_of_nonneg_left var h4)
  have e : h ^ 2 / 4 * (2 * |m| * (2 / d)) = 2 * (|m| * h ^ 2 / (2 * d)) := by
    field_simp
    ring
  rw [e] at this
  linarith

/-! ### The exponential moment of one jump -/

/-- The effective variance. -/
def wide (d h : ℝ) : ℝ := d + 5 * h ^ 2 / 4

def jumpWeight (h θ : ℝ) (j : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * (h * j)))

lemma jump_mgf {h : ℝ} (hh : 0 < h) (hd : 0 < d) (θ : ℝ) :
    (∫⁻ j, jumpWeight h θ j ∂migrationLaw d h)
      ≤ ENNReal.ofReal (Real.exp (θ ^ 2 * wide d h / 2)) := by
  have v : d.toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hd
  set m := θ * d with hm
  set γ := gaussianReal m d.toNNReal with hγ
  have bdd : Integrable (fun z => Real.exp (θ * err h z)) γ := by
    refine Integrable.mono' (g := fun _ => Real.exp (|θ| * (h / 2))) (integrable_const _)
      ((err_measurable h).const_mul θ).exp.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    calc θ * err h z ≤ |θ * err h z| := le_abs_self _
      _ = |θ| * |err h z| := abs_mul _ _
      _ ≤ |θ| * (h / 2) := mul_le_mul_of_nonneg_left (err_abs_le hh z) (abs_nonneg _)
  have tilt : ∀ z, dens d z * Real.exp (θ * snap h z)
      = Real.exp (θ ^ 2 * d / 2) * (gaussianPDFReal m d.toNNReal z * Real.exp (θ * err h z)) := by
    intro z
    have e1 : θ * snap h z = θ * z + θ * err h z := by unfold err; ring
    have e2 : dens d z * Real.exp (θ * z)
        = Real.exp (θ ^ 2 * d / 2) * gaussianPDFReal m d.toNNReal z := by
      rw [dens_eq hd]
      unfold gaussianPDFReal
      rw [Real.coe_toNNReal _ hd.le, mul_assoc, ← Real.exp_add,
        mul_left_comm (Real.exp _), ← Real.exp_add]
      congr 2
      rw [hm]; field_simp; ring
    rw [e1, Real.exp_add, ← mul_assoc, e2, mul_assoc]
  have whole : Integrable (fun z => Real.exp (θ * snap h z)) (gaussianReal 0 d.toNNReal) := by
    rw [gaussianReal_of_var_ne_zero _ v,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have base : Integrable (fun z => gaussianPDFReal m d.toNNReal z * Real.exp (θ * err h z)) := by
      have b := bdd
      rw [hγ, gaussianReal_of_var_ne_zero _ v,
        integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
          (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at b
      simpa [toReal_gaussianPDF] using b
    refine (base.const_mul (Real.exp (θ ^ 2 * d / 2))).congr (Eventually.of_forall fun z => ?_)
    show _ = (gaussianPDF 0 d.toNNReal z).toReal • Real.exp (θ * snap h z)
    rw [toReal_gaussianPDF, smul_eq_mul]
    exact (tilt z).symm
  have value : (∫ z, Real.exp (θ * snap h z) ∂gaussianReal 0 d.toNNReal)
      = Real.exp (θ ^ 2 * d / 2) * ∫ z, Real.exp (θ * err h z) ∂γ := by
    rw [integral_gaussianReal_eq_integral_smul v, hγ,
      integral_gaussianReal_eq_integral_smul v, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => tilt z)
  -- Hoeffding for the rounding error
  have hoeff : (∫ z, Real.exp (θ * err h z) ∂γ)
      ≤ Real.exp (θ * (∫ z, err h z ∂γ) + θ ^ 2 * h ^ 2 / 8) := by
    have sub := hasSubgaussianMGF_of_mem_Icc (μ := γ) (X := err h) (a := -(h / 2)) (b := h / 2)
      (err_measurable h).aemeasurable
      (Eventually.of_forall fun z => abs_le.mp (err_abs_le hh z))
    have le := sub.mgf_le θ
    unfold mgf at le
    set c := ∫ z, err h z ∂γ with hc
    have split : (∫ z, Real.exp (θ * err h z) ∂γ)
        = Real.exp (θ * c) * ∫ z, Real.exp (θ * (err h z - c)) ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show Real.exp (θ * err h z) = Real.exp (θ * c) * Real.exp (θ * (err h z - c))
      rw [← Real.exp_add]; ring_nf
    rw [split, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (le_trans le (le_of_eq ?_)) (Real.exp_pos _).le
    congr 1
    have n : ‖h / 2 - -(h / 2)‖ = h := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring
    push_cast
    rw [n]; ring
  have mean : θ * (∫ z, err h z ∂γ) ≤ θ ^ 2 * h ^ 2 / 2 := by
    have b := mean_err hh hd m
    calc θ * (∫ z, err h z ∂γ) ≤ |θ * ∫ z, err h z ∂γ| := le_abs_self _
      _ = |θ| * |∫ z, err h z ∂γ| := abs_mul _ _
      _ ≤ |θ| * (|m| * h ^ 2 / (2 * d)) := mul_le_mul_of_nonneg_left b (abs_nonneg _)
      _ = θ ^ 2 * h ^ 2 / 2 := by
        rw [hm, abs_mul, abs_of_pos hd, ← sq_abs θ]; field_simp
  unfold migrationLaw
  rw [lintegral_map (measurable_of_countable _) (jumpIndex_measurable h)]
  change (∫⁻ z, ENNReal.ofReal (Real.exp (θ * snap h z)) ∂gaussianReal 0 d.toNNReal) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal whole
    (Eventually.of_forall fun z => (Real.exp_pos _).le), value]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_left hoeff (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold wide
  nlinarith [mean]

end

end Lip2105

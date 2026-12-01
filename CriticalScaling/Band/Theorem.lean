import CriticalScaling.Band.UpperBound
import CriticalScaling.Band.Recursion

/-! The complete critical-scale limit for the fixed-height centered band. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

private lemma fixed_band_measurable {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (Function.uncurry (fixedBandRate f)) :=
  Measurable.ite (measurableSet_lt (continuous_snd.abs.measurable :
    Measurable (fun p : ℝ × ℝ => |p.2|)) (hf.comp continuous_fst).measurable)
      measurable_const measurable_const

private lemma fixed_band_bounds (f : ℝ → ℝ) (s y : ℝ) :
    1 ≤ fixedBandRate f s y ∧ fixedBandRate f s y ≤ 2 := by
  unfold fixedBandRate
  split <;> norm_num

set_option maxHeartbeats 0 in
theorem fixed_band_upper_bound {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (κ : ℝ) (hκ : 0 < κ) (t : ℝ) (ht : 0 < t) (x c₀ : ℝ)
    (hc : (c₀ : EReal) < cutoffValue (fixedBandRate f) κ t x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ d h : ℝ, 0 < d → d < δ → 0 < h → h < δ * d →
      ∀ ν : OffspringLaw, ValidOffspring ν d →
      ∀ᶠ K : ℕ in atTop, tapeLaw (fixedBandRate f) ν (κ / Real.log (K : ℝ)) d h
        {ω | logDensity κ d h t x K ω < (c₀ : EReal)} < ENNReal.ofReal η := by
  let r := fixedBandRate f
  have hr : Measurable (Function.uncurry r) := fixed_band_measurable hf.continuous
  have rb (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : 0 ≤ r s y ∧ r s y ≤ 2 :=
    ⟨zero_le_one.trans (fixed_band_bounds f s y).1, (fixed_band_bounds f s y).2⟩
  have absr (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |r s y| ≤ 2 := by
    rw [abs_of_nonneg (rb s hs y).1]
    exact (rb s hs y).2
  obtain ⟨c₂, c₀₂, c₂v⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have diff : 0 < c₂ - c₀ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp c₀₂)
  let E := 2 * (κ + t * 2 + 1)
  have E0 : 0 < E := by dsimp [E]; positivity
  obtain ⟨ℓ, ℓ0, repair⟩ := concentration (r := r) (E := E + 1) ht hκ
    (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hr rb
  let m := min (ℓ / (1024 * (E + 1)))
    (min (κ / (128 * (E + 1))) ((c₂ - c₀) / (32 * (E + 1))))
  have m0 : 0 < m := by dsimp [m]; positivity
  have mℓ : m ≤ ℓ / (1024 * (E + 1)) := min_le_left _ _
  have mκ : m ≤ κ / (128 * (E + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have mc : m ≤ (c₂ - c₀) / (32 * (E + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let lam := min (m / 4) (min (1 / 8) (1 / (128 * (1 + Real.log 2))))
  have log0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have lam0 : 0 < lam := by dsimp [lam]; positivity
  have lamm : lam ≤ m / 4 := min_le_left _ _
  have lam8 : lam ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have lamlog : lam * Real.log 2 ≤ 1 / 64 := by
    have hi : lam ≤ 1 / (128 * (1 + Real.log 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have cmp := (le_div_iff₀ (by positivity : 0 < 128 * (1 + Real.log 2))).mp hi
    nlinarith only [cmp, lam0]
  let v := Real.exp (1 / lam) - 1
  have v0 : 0 ≤ v := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  let a := 1 / (64 * Real.exp 2 * (1 + v))
  have a0 : 0 < a := by dsimp [a]; positivity
  have ea : a * (64 * Real.exp 2 * (1 + v)) = 1 := by dsimp [a]; field_simp
  have a1 : a ≤ 1 := by
    have hlo : (1 : ℝ) ≤ 64 * Real.exp 2 * (1 + v) := by
      have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [h, v0, mul_nonneg (sub_nonneg.mpr h) v0]
    exact (div_le_one (by positivity)).mpr hlo
  let δ := min a (min (1 / 4) (m / 4))
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δa : δ ≤ a := min_le_left _ _
  have δ4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have δm : δ ≤ m / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, δ0, fun d h d0 dδ h0 hδ ν hν => ?_⟩
  have d4 : d ≤ 1 / 4 := dδ.le.trans δ4
  have dR : d ≤ 1 / (2 + 1 : ℝ) := by linarith only [d4]
  have d1 : d ≤ 1 / 3 := by linarith only [d4]
  have hhd : h ≤ d := hδ.le.trans (mul_le_of_le_one_left d0.le (by linarith only [δ4]))
  have hha : h / d ≤ a := (div_le_iff₀ d0).mpr
    (hδ.le.trans (mul_le_mul_of_nonneg_right δa d0.le))
  have hv : ENNReal.ofReal v * ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤
      (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul v0,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    have hA : v * (4 * Real.exp 2 * (2 * a + h / d)) ≤
        v * (4 * Real.exp 2 * (3 * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hha]) (by positivity)) v0
    have hB : v * (4 * Real.exp 2 * (3 * a)) ≤ (3 / 16 : ℝ) := by
      have hp : 0 ≤ 12 * Real.exp 2 * a := by positivity
      nlinarith only [ea, hp]
    exact hA.trans (hB.trans (by norm_num))
  have lamd : lam * d < 1 := by
    have cap := (mul_le_mul_of_nonneg_right lam8 d0.le).trans
      (mul_le_mul_of_nonneg_left d4 (by norm_num))
    linarith only [cap]
  let α := (1 - lam * d) * (d / wide d h)
  have Wpos : 0 < wide d h := by unfold wide; positivity
  have Wd : d ≤ wide d h := by unfold wide; nlinarith only [sq_nonneg h]
  have αle : α ≤ d / wide d h :=
    mul_le_of_le_one_left (div_nonneg d0.le Wpos.le) (by nlinarith only [mul_nonneg lam0.le d0.le])
  have gap : 1 - α ≤ (lam + 5 * δ ^ 2 / 4) * d := by
    have hsq : h ^ 2 ≤ δ ^ 2 * d ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ h0.le hδ.le 2
    have bound : 5 * h ^ 2 / 4 + lam * d ^ 2 ≤ ((lam + 5 * δ ^ 2 / 4) * d) * d := by
      nlinarith only [hsq]
    have r : 1 - α = (5 * h ^ 2 / 4 + lam * d ^ 2) / wide d h := by
      dsimp [α, wide]
      field_simp
      ring
    rw [r]
    apply (div_le_iff₀ Wpos).mpr
    exact bound.trans (mul_le_mul_of_nonneg_left Wd (by positivity))
  have δsq : δ ^ 2 ≤ δ := by
    nlinarith only [mul_nonneg δ0.le (show 0 ≤ 1 - δ by linarith only [δ4])]
  have capm : lam + 5 * δ ^ 2 / 4 ≤ m := by linarith only [lamm, δm, δsq, m0]
  have αhalf : 1 / 2 ≤ α := by
    have coef : lam + 5 * δ ^ 2 / 4 ≤ 1 / 2 := by linarith only [lam8, δsq, δ4]
    have L := mul_le_mul_of_nonneg_right coef d0.le
    linarith only [gap, L, d4]
  let z := d / 64
  have z0 : 0 < z := by dsimp [z]; positivity
  have hz : min (d * (1 : ℝ) ^ 2 / 64) (1 / 4) = z := by
    dsimp [z]
    rw [one_pow, mul_one, min_eq_left (by linarith only [d4])]
  let μ := min (z * ℓ / 8) (min (κ / 32) (min ((c₂ - c₀) / 8) (1 / 8)))
  have μ0 : 0 < μ := by dsimp [μ]; positivity
  have μℓ : μ ≤ z * ℓ / 8 := min_le_left _ _
  have μκ : μ ≤ κ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have μc : μ ≤ (c₂ - c₀) / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have μ8 : μ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have kinetic : (1 - α) * E ≤ m * d * E :=
    mul_le_mul_of_nonneg_right
      (gap.trans (mul_le_mul_of_nonneg_right capm d0.le)) E0.le
  have scaleKinetic (B : ℝ) (bound : m * E ≤ B) : (1 - α) * E ≤ d * B := by
    have scaled := mul_le_mul_of_nonneg_left bound d0.le
    nlinarith only [scaled, kinetic]
  have ml : m * E ≤ ℓ / 1024 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1024 * (E + 1))).mp mℓ
    nlinarith only [h, m0]
  have mk : m * E ≤ κ / 128 := by
    have h := (le_div_iff₀ (by positivity : 0 < 128 * (E + 1))).mp mκ
    nlinarith only [h, m0]
  have md : m * E ≤ (c₂ - c₀) / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * (E + 1))).mp mc
    nlinarith only [h, m0]
  obtain ⟨σ, σ0, small⟩ := exists_small_positive_width_times hf.continuous
    (T := t) (mul_pos a0 μ0)
  let χ := cantorCharge f σ a
  let H := χ 0 t
  have H0 : 0 ≤ H := cantor_charge_nonneg a0.le _ _ _ _
  have Hμ : H < μ := by
    dsimp [H, χ, cantorCharge]
    apply (div_lt_iff₀ a0).mpr
    rw [mul_comm]
    simpa only [smallPositiveWidths, inter_comm] using ENNReal.toReal_lt_of_lt_ofReal small
  let q := truncatedBandRate f σ
  have sandwich := truncated_band_sandwich hf σ0
  obtain ⟨qm, Q, _, hQc, horder, move, _⟩ := sandwich t x E μ ht E0.le μ0
  have Qb (s y : ℝ) : 1 ≤ Q s y ∧ Q s y ≤ 2 :=
    ⟨(horder s y).1.trans ((horder s y).2.1.trans (horder s y).2.2.1), (horder s y).2.2.2⟩
  have qQ (s y : ℝ) : q s y ≤ Q s y := (horder s y).2.2.1
  refine upper_core_with_charges κ hκ t ht x c₀ 1 2 one_pos (by norm_num) η hη
    Q hQc.measurable hQc.continuousOn (fun s _ y => Qb s y) d h d0 dR h0
    r (fun s _ y => fixed_band_bounds f s y) ν hν α αhalf αle χ H H0
    (by linarith only [Hμ, μ8]) (fun s u _ _ _ => cantor_charge_nonneg a0.le _ _ _ _)
    (fun P τ hτ hP => cantor_charge_sum a0 hτ f hf.continuous P hP) ?_ ?_
  · intro p p0 pt pe
    dsimp only
    rw [hz]
    intro windows prefixes
    obtain ⟨g, g0, gt, ge, costs⟩ := move p p0 pe
    have qabs (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |q s y| ≤ 2 := by
      have lb := truncated_band_bounds f σ s y
      rw [abs_of_nonneg (zero_le_one.trans lb.1)]
      exact lb.2.trans (rb s hs y).2
    have monoCost (a b : ℝ) (a0 : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ t) :
        cost r t g b - cost r t g a ≤ cost q t g b - cost q t g a := by
      have cmp := cost_le_of_path_errors (p := r) (q := q) (f := g) (g := g)
        (w := fun _ => 0) (e := 0) ht.le hr (truncated_band_measurable hf.continuous σ)
        absr qabs intervalIntegrable_const (by simp) (by simp)
        (fun s _ => by simpa using (truncated_band_bounds f σ (t - s) (g.pos s)).2) a0 ab bt
      simpa using cmp
    let e := (1 - α) * E + H + μ
    have eκ : e < κ / 4 := by
      have kb := scaleKinetic _ mk
      have small := mul_le_mul_of_nonneg_right d4 (show 0 ≤ κ / 128 by positivity)
      dsimp [e]
      linarith only [kb, small, Hμ, μκ, hκ]
    have eℓ : e < z * ℓ := by
      have kb := scaleKinetic _ ml
      have lp := mul_pos z0 ℓ0
      have form : d * (ℓ / 1024) = (z * ℓ) / 16 := by dsimp [z]; ring
      rw [form] at kb
      dsimp [e]
      linarith only [kb, lp, Hμ, μℓ]
    have ec : c₀ + e < c₂ := by
      have kb := scaleKinetic _ md
      have small := mul_le_mul_of_nonneg_right d4 (show 0 ≤ (c₂ - c₀) / 32 by positivity)
      dsimp [e]
      linarith only [kb, small, diff, Hμ, μc]
    have fcost (a b : ℝ) (a0 : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ t) :
        cost r t g b - cost r t g a ≤ κ + e - z * (b - a) := by
      dsimp [e]
      linarith only [monoCost a b a0 ab bt, costs a b a0 ab bt, windows a b a0 ab bt]
    have fpref (s : ℝ) (hs : s ∈ Icc 0 t) : cost r t g s ≤ c₀ + e := by
      have cm := monoCost 0 s le_rfl hs.1 hs.2
      have tr := costs 0 s le_rfl hs.1 hs.2
      have zero (r' : Growth) (p' : Path) : cost r' t p' 0 = 0 := by simp [cost]
      rw [zero, zero, sub_zero, sub_zero] at cm tr
      dsimp [e]
      linarith only [cm, tr, prefixes s hs]
    have Ebound : energy g t ≤ E + 1 := ge.trans (by linarith only [μ8])
    obtain ⟨u, u0, ut, viable, pref⟩ := repair g Ebound e z (c₀ + e) z0.le eκ eℓ fcost fpref
    have val := value_le ht.le (integrand_integrable hr absr ht.le) u
      (u0.trans (g0.trans p0)) (ut.trans (gt.trans pt)) viable pref
    exact (not_lt_of_ge (val.trans (EReal.coe_le_coe_iff.mpr ec.le))) c₂v
  · simpa only [hz, show (2 : ℝ) + 1 = 3 by norm_num, α, χ, r] using
      (fun τ hτ Dm hDm => by
        obtain ⟨C, C0, bound⟩ := cantor_sampled_cell_bound hf σ0 a0 a1 d0 d1 h0 hhd lam0 lamd lamlog
          hv Q qQ τ hτ Dm hDm
        refine ⟨C, C0, bound.mono ?_⟩
        intro ε hε j _ l J D w b D0 DD w0 wD b1 b2 Hinside Hfar
        exact hε j l J D w b D0 DD w0 wD b1 b2 Hinside Hfar)

theorem fixed_band_solution {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    Conclusion (fixedBandRate f) := by
  apply conclusion_of_bounds _ (fixed_band_measurable hf.continuous) 2
  · intro s _ y
    rw [abs_of_nonneg (zero_le_one.trans (fixed_band_bounds f s y).1)]
    exact (fixed_band_bounds f s y).2
  · exact fixed_band_upper_bound hf
  · exact fixed_band_lower_bound f hf.continuous

/-- The critical-scale formula for the fixed-height 2/1 band, including when
the boundaries meet on a fat Cantor set. -/
theorem cantor_band_solution (C : Set ℝ) :
    Conclusion (cantorBandRate C) :=
  fixed_band_solution ((Metric.lipschitz_infDist_pt C).const_min 1)

end
end Lip2105

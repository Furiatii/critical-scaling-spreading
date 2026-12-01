import CriticalScaling.Interfaces.InterfaceLimits

/-! Energy and growth errors can be assembled uniformly on all subintervals. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal

/-- A time-dependent growth error and an energy error bound the cost of the
perturbed path, with the same bound on every subinterval. -/
theorem cost_le_of_path_errors {p q : Growth} {f g : Path} {w : ℝ → ℝ} {t R e : ℝ}
    (ht : 0 ≤ t) (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (bp : ∀ s : ℝ, 0 ≤ s → ∀ y, |p s y| ≤ R)
    (bq : ∀ s : ℝ, 0 ≤ s → ∀ y, |q s y| ≤ R)
    (hw : IntervalIntegrable w volume 0 t) (wn : ∀ s ∈ Icc 0 t, 0 ≤ w s)
    (henergy : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      energy g b - energy g a ≤ energy f b - energy f a + e)
    (hgrowth : ∀ s ∈ Icc 0 t, q (t - s) (f.pos s) ≤ p (t - s) (g.pos s) + w (t - s))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    cost p t g b - cost p t g a ≤
      cost q t f b - cost q t f a + e + ∫ s in (0 : ℝ)..t, w s := by
  have ha' : a ∈ Icc (0 : ℝ) t := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) t := ⟨ha.trans hab, hb⟩
  have ip := integrand_integrable hp bp ht g
  have iq := integrand_integrable hq bq ht f
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 t := by
    rw [uIcc_of_le hab, uIcc_of_le ht]
    exact Icc_subset_Icc ha hb
  let wc := (Icc (0 : ℝ) t).indicator w
  have wci : Integrable wc volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hw)
  have wcn (s : ℝ) : 0 ≤ wc s := indicator_nonneg wn s
  have wcI : (∫ s, wc s) = ∫ s in (0 : ℝ)..t, w s := by
    change (∫ s, (Icc (0 : ℝ) t).indicator w s) = _
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le ht,
      integral_Icc_eq_integral_Ioc]
  have wrev : Integrable (fun s => wc (t - s)) volume := wci.comp_sub_left t
  have wlim : (∫ s in a..b, wc (t - s)) ≤ ∫ s in (0 : ℝ)..t, w s := by
    rw [intervalIntegral.integral_of_le hab, ← wcI, ← integral_sub_left_eq_self wc volume t]
    exact setIntegral_le_integral wrev (Eventually.of_forall fun s => wcn (t - s))
  have eg := sq_integrable g ha hb'.1
  have ef := sq_integrable f ha hb'.1
  have mon : (∫ s in a..b, integrand p t g s) ≤
      ∫ s in a..b, integrand q t f s +
        (((g.velocity s)^2 / 2 - (f.velocity s)^2 / 2) + wc (t - s)) := by
    refine intervalIntegral.integral_mono_on hab (ip.mono_set hsub)
      ((iq.mono_set hsub).add ((eg.sub ef).add wrev.intervalIntegrable)) fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) t := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hts : t - s ∈ Icc (0 : ℝ) t := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have hg := hgrowth s hs'
    have hwc : wc (t - s) = w (t - s) := indicator_of_mem hts _
    unfold integrand
    linarith
  rw [intervalIntegral.integral_add (iq.mono_set hsub) ((eg.sub ef).add wrev.intervalIntegrable),
    intervalIntegral.integral_add (eg.sub ef) wrev.intervalIntegrable,
    intervalIntegral.integral_sub eg ef, ← energy_sub g ha hb'.1, ← energy_sub f ha hb'.1] at mon
  have cp := action_eq ip ha' hb'
  have cq := action_eq iq ha' hb'
  change (∫ s in a..b, integrand p t g s) = cost p t g b - cost p t g a at cp
  change (∫ s in a..b, integrand q t f s) = cost q t f b - cost q t f a at cq
  rw [cp, cq] at mon
  linarith only [mon, wlim, henergy a b ha hab hb]

/-- The same interval-cost estimate when the growth comparison may fail on a
measurable subset of the time window. -/
theorem cost_le_of_bad_times {p q : Growth} {f g : Path} {S : Set ℝ} {t R e d : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (bp : ∀ s : ℝ, 0 ≤ s → ∀ y, 0 ≤ p s y ∧ p s y ≤ R)
    (bq : ∀ s : ℝ, 0 ≤ s → ∀ y, 0 ≤ q s y ∧ q s y ≤ R)
    (hS : MeasurableSet S) (hSt : S ⊆ Icc 0 t)
    (henergy : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      energy g b - energy g a ≤ energy f b - energy f a + e)
    (hgrowth : ∀ s ∈ Icc 0 t, t - s ∉ S →
      q (t - s) (f.pos s) ≤ p (t - s) (g.pos s) + d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    cost p t g b - cost p t g a ≤
      cost q t f b - cost q t f a + e + (t * d + (volume S).toReal * R) := by
  let v := S.indicator (fun _ : ℝ => R)
  have hv : Integrable v volume :=
    (integrable_indicator_iff hS).mpr
      (integrableOn_const ((measure_mono hSt).trans_lt (show volume (Icc (0 : ℝ) t) < ⊤ from measure_Icc_lt_top)).ne)
  have hW : IntervalIntegrable (fun s => d + v s) volume 0 t :=
    intervalIntegrable_const.add hv.intervalIntegrable
  have hWI : (∫ s in (0 : ℝ)..t, d + v s) = t * d + (volume S).toReal * R := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hv.intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    congr 1
    change (∫ s in (0 : ℝ)..t, S.indicator (fun _ : ℝ => R) s) = _
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      integral_indicator_const _ hS, measureReal_restrict_apply hS,
      Set.inter_eq_left.mpr hSt, measureReal_def, smul_eq_mul]
  have hpc (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |p s y| ≤ R := by
    rw [abs_of_nonneg (bp s hs y).1]
    exact (bp s hs y).2
  have hqc (s : ℝ) (hs : 0 ≤ s) (y : ℝ) : |q s y| ≤ R := by
    rw [abs_of_nonneg (bq s hs y).1]
    exact (bq s hs y).2
  rw [← hWI]
  refine cost_le_of_path_errors ht hp hq hpc hqc hW
    (fun s _ => add_nonneg hd (indicator_nonneg (fun _ _ => hR) _)) henergy ?_ ha hab hb
  intro s hs
  by_cases h : t - s ∈ S
  · have hvs : v (t - s) = R := indicator_of_mem h _
    rw [hvs]
    have h0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    linarith only [(bq _ h0 (f.pos s)).2, (bp _ h0 (g.pos s)).1, hd]
  · have hvs : v (t - s) = 0 := indicator_of_notMem h _
    rw [hvs, add_zero]
    exact hgrowth s hs h


/-- An L² bound on the difference of the two velocities controls the increase of
kinetic energy on every subinterval of the observation window. -/
theorem energy_le_of_velocity_error {f g : Path} {t E B ξ : ℝ}
    (hξ : 0 < ξ) (hf : energy f t ≤ E)
    (hB : (∫ s in (0 : ℝ)..t, (g.velocity s - f.velocity s)^2 / 2) ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    energy g b - energy g a ≤
      energy f b - energy f a + ξ * E + (1 + 1 / ξ) * B := by
  have hb0 := ha.trans hab
  have ht := hb0.trans hb
  have idiff (u : ℝ) (hu : 0 ≤ u) :
      IntervalIntegrable (fun s => (g.velocity s - f.velocity s)^2 / 2) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu]
    exact (((g.locallySquareIntegrable u hu).sub (f.locallySquareIntegrable u hu)).integrable_sq).div_const 2
  have idab := (idiff a ha).symm.trans (idiff b hb0)
  have ih := sq_integrable f ha hb0
  have igh := sq_integrable g ha hb0
  have hdrag : (∫ s in a..b, (g.velocity s - f.velocity s)^2 / 2) ≤ B :=
    (intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun s => by positivity) (idiff t ht)).trans hB
  have hEab : energy f b - energy f a ≤ E := by
    have hfa := energy_mono f le_rfl ha
    rw [energy_zero] at hfa
    linarith only [hfa, hf, energy_mono f hb0 hb]
  have mon : (∫ s in a..b, (g.velocity s)^2 / 2) ≤
      ∫ s in a..b, (1 + ξ) * ((f.velocity s)^2 / 2) +
        (1 + 1 / ξ) * ((g.velocity s - f.velocity s)^2 / 2) := by
    apply intervalIntegral.integral_mono_on hab igh
      ((ih.const_mul (1 + ξ)).add (idab.const_mul (1 + 1 / ξ)))
    intro s _
    let u := f.velocity s
    let v := g.velocity s - f.velocity s
    change (g.velocity s)^2 / 2 ≤ (1 + ξ) * (u^2 / 2) + (1 + 1 / ξ) * (v^2 / 2)
    have heq : g.velocity s = u + v := by dsimp [u, v]; ring
    rw [heq]
    have hs : ξ * ((1 + ξ) * (u^2 / 2) + (1 + 1 / ξ) * (v^2 / 2) -
        (u + v)^2 / 2) = (ξ * u - v)^2 / 2 := by
      field_simp
      ring
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hξ (sub_neg.mpr hn)
    rw [hs] at hneg
    exact (not_lt_of_ge (by positivity)) hneg
  rw [intervalIntegral.integral_add (ih.const_mul (1 + ξ)) (idab.const_mul (1 + 1 / ξ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← energy_sub g ha hb0, ← energy_sub f ha hb0] at mon
  have h1 := mul_le_mul_of_nonneg_left hEab hξ.le
  have h2 := mul_le_mul_of_nonneg_left hdrag (by positivity : 0 ≤ 1 + 1 / ξ)
  linarith only [mon, h1, h2]

end Lip2105

import CriticalScaling.Continuous.Concentrate

/-! Pushing a path by a small smooth displacement: endpoints are kept, the energy barely
changes, and the cost for one rate is controlled by the cost for another. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- A Lipschitz function of an absolutely continuous one is absolutely continuous. -/
lemma lip_comp_ac {g f : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have K1 : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨δ, δ0, H⟩ := hf (ε / (K + 1)) (div_pos hε K1)
  refine ⟨δ, δ0, fun E hE hsum => ?_⟩
  have h := H E hE hsum
  have le : ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2))
      ≤ (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hg.dist_le_mul _ _
  refine lt_of_le_of_lt le ?_
  have s0 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have a1 : (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
      ≤ (K + 1) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    mul_le_mul_of_nonneg_right (by linarith) s0
  have a2 := mul_lt_mul_of_pos_left h K1
  have e : ((K : ℝ) + 1) * (ε / (K + 1)) = ε := by field_simp
  linarith

/-- Zero at the endpoints, one away from them. -/
def ramp (t lam s : ℝ) : ℝ := max 0 (min 1 (min (s / lam) ((t - s) / lam)))

def rampD (t lam s : ℝ) : ℝ :=
  if 0 < s ∧ s < lam then 1 / lam else if t - lam < s ∧ s < t then -(1 / lam) else 0

lemma ramp_nonneg (t lam s : ℝ) : 0 ≤ ramp t lam s := le_max_left _ _

lemma ramp_le_one (t lam s : ℝ) : ramp t lam s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma ramp_zero {t lam : ℝ} : ramp t lam 0 = 0 := by
  unfold ramp
  rw [zero_div]
  exact max_eq_left (le_trans (min_le_right _ _) (min_le_left _ _))

lemma ramp_end {t lam : ℝ} : ramp t lam t = 0 := by
  unfold ramp
  rw [sub_self, zero_div]
  exact max_eq_left (le_trans (min_le_right _ _) (min_le_right _ _))

lemma ramp_one {t lam s : ℝ} (l0 : 0 < lam) (h1 : lam ≤ s) (h2 : s ≤ t - lam) :
    ramp t lam s = 1 := by
  unfold ramp
  have a : 1 ≤ s / lam := by rw [le_div_iff₀ l0]; linarith
  have b : 1 ≤ (t - s) / lam := by rw [le_div_iff₀ l0]; linarith
  rw [min_eq_left (le_min a b), max_eq_right zero_le_one]

lemma ramp_lip {t lam : ℝ} (l0 : 0 < lam) :
    LipschitzWith (Real.toNNReal (1 / lam)) (ramp t lam) := by
  have c : (0 : ℝ) ≤ 1 / lam := by positivity
  have l1 : LipschitzWith (Real.toNNReal (1 / lam)) fun s : ℝ => s / lam := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
    rw [Real.coe_toNNReal _ c, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos l0]
    ring
  have l2 : LipschitzWith (Real.toNNReal (1 / lam)) fun s : ℝ => (t - s) / lam := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
    rw [Real.coe_toNNReal _ c, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos l0,
      show t - x - (t - y) = -(x - y) by ring, abs_neg]
    ring
  have m := (l1.min l2).const_min 1
  rw [max_self] at m
  exact m.const_max 0

lemma ramp_deriv {t lam s : ℝ} (l0 : 0 < lam) (small : 2 * lam < t) (n0 : s ≠ 0)
    (n1 : s ≠ lam) (n2 : s ≠ t - lam) (n3 : s ≠ t) :
    HasDerivAt (ramp t lam) (rampD t lam s) s := by
  rcases lt_or_gt_of_ne n0 with h0 | h0
  · have d : rampD t lam s = 0 := by
      unfold rampD
      rw [if_neg (fun h => absurd h.1 (not_lt.mpr h0.le)), if_neg (fun h => by linarith [h.1])]
    rw [d]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with x hx
    unfold ramp
    have : x / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hx) l0.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) this))
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · have d : rampD t lam s = 1 / lam := by unfold rampD; rw [if_pos ⟨h0, h1⟩]
    rw [d]
    refine ((hasDerivAt_id s).div_const lam).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    show ramp t lam x = x / lam
    have a : x / lam ≤ 1 := by rw [div_le_one l0]; exact hx.2.le
    have b : x / lam ≤ (t - x) / lam :=
      div_le_div_of_nonneg_right (by linarith [hx.2]) l0.le
    unfold ramp
    rw [min_eq_left b, min_eq_right a, max_eq_right (div_nonneg hx.1.le l0.le)]
  rcases lt_or_gt_of_ne n2 with h2 | h2
  · have d : rampD t lam s = 0 := by
      unfold rampD
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.1])]
    rw [d]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with x hx
    exact ramp_one l0 hx.1.le hx.2.le
  rcases lt_or_gt_of_ne n3 with h3 | h3
  · have d : rampD t lam s = -(1 / lam) := by
      unfold rampD
      rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨h2, h3⟩]
    rw [d]
    have der : HasDerivAt (fun x => (t - x) / lam) (-(1 / lam)) s := by
      have := ((hasDerivAt_id s).const_sub t).div_const lam
      simpa [neg_div] using this
    refine der.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h2 h3] with x hx
    have a : (t - x) / lam ≤ 1 := by rw [div_le_one l0]; linarith [hx.1]
    have b : (t - x) / lam ≤ x / lam :=
      div_le_div_of_nonneg_right (by linarith [hx.1]) l0.le
    unfold ramp
    rw [min_eq_right b, min_eq_right a,
      max_eq_right (div_nonneg (by linarith [hx.2]) l0.le)]
  · have d : rampD t lam s = 0 := by
      unfold rampD
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2])]
    rw [d]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h3] with x hx
    unfold ramp
    have : (t - x) / lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [show t < x from hx]) l0.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) this))

lemma rampD_measurable (t lam : ℝ) : Measurable (rampD t lam) := by
  unfold rampD
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

lemma rampD_bound {t lam s : ℝ} (l0 : 0 < lam) : |rampD t lam s| ≤ 1 / lam := by
  have c : (0 : ℝ) ≤ 1 / lam := by positivity
  unfold rampD
  split
  · rw [abs_of_nonneg c]
  · split
    · rw [abs_neg, abs_of_nonneg c]
    · rw [abs_zero]; exact c

/-- A small spatial displacement controls the action for space-time rates whenever
the growth comparison holds at each time. -/
theorem shift_growth_path {ψ ψ' : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (hψ : ∀ y, HasDerivAt ψ (ψ' y) y) (hψm : Measurable ψ') (hψ1 : ∀ y, |ψ y| ≤ 1)
    (hψL : ∀ y, |ψ' y| ≤ L) {t R E μ δ0 : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hμ : 0 < μ) (hδ0 : 0 < δ0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ0 ∧
      ∀ q p : Growth, Measurable (Function.uncurry q) → Measurable (Function.uncurry p) →
        (∀ s y, 0 ≤ q s y ∧ q s y ≤ R) → (∀ s y, 0 ≤ p s y ∧ p s y ≤ R) →
        (∀ s y, q s y ≤ p s (y + δ * ψ y)) →
        ∀ f : Path, energy f t ≤ E →
          ∃ g : Path, g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧ energy g t ≤ E + μ ∧
            ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
              cost p t g b - cost p t g a
                ≤ cost q t f b - cost q t f a + μ := by
  set lam : ℝ := min (t / 4) (μ / (8 * (R + 1))) with hlam
  have l0 : 0 < lam := lt_min (by linarith) (div_pos hμ (by linarith))
  have small : 2 * lam < t := by
    have : lam ≤ t / 4 := min_le_left _ _
    linarith
  have lR : 8 * (R + 1) * lam ≤ μ := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 8 * (R + 1))).mp
      (show lam ≤ μ / (8 * (R + 1)) from min_le_right _ _)
    linarith
  set W : ℝ := 3 * L * E + 2 * E / lam + 2 * t / lam with hW
  have W0 : 0 ≤ W := by
    have a : 0 ≤ 3 * L * E := mul_nonneg (mul_nonneg (by norm_num) L0) hE
    have b : 0 ≤ 2 * E / lam := div_nonneg (by linarith) l0.le
    have c : 0 ≤ 2 * t / lam := div_nonneg (by linarith) l0.le
    linarith
  set δ : ℝ := min (min δ0 (1 / (L + 1))) (min lam (μ / (2 * (W + 1)))) with hδ
  have δpos : 0 < δ :=
    lt_min (lt_min hδ0 (div_pos one_pos (by linarith)))
      (lt_min l0 (div_pos hμ (by linarith)))
  have δL : δ * L ≤ 1 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < L + 1)).mp
      (show δ ≤ 1 / (L + 1) from le_trans (min_le_left _ _) (min_le_right _ _))
    nlinarith only [h, δpos]
  have δlam : δ / lam ≤ 1 := by
    rw [div_le_one l0]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have δW : δ * W ≤ μ / 2 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (W + 1))).mp
      (show δ ≤ μ / (2 * (W + 1)) from le_trans (min_le_right _ _) (min_le_right _ _))
    nlinarith only [h, δpos]
  refine ⟨δ, δpos, le_trans (min_le_left _ _) (min_le_left _ _),
    fun q p qm pm qb pb key f fE => ?_⟩
  set F : ℝ → ℝ := fun s => f.pos 0 + ∫ u in (0 : ℝ)..s, f.velocity u with hF
  set G : ℝ → ℝ := fun s => F s + δ * (ramp t lam s * ψ (F s)) with hG
  set w : ℝ → ℝ := fun s => f.velocity s * (1 + δ * (ramp t lam s * ψ' (F s)))
    + δ * (rampD t lam s * ψ (F s)) with hw
  have Fpos : ∀ s : ℝ, 0 ≤ s → f.pos s = F s := fun s hs => f.primitive s hs
  have F0 : F 0 = f.pos 0 := by simp [hF]
  have G0 : G 0 = f.pos 0 := by simp [hG, ramp_zero, F0]
  have Gt : G t = f.pos t := by
    simp [hG, ramp_end, Fpos t ht.le]
  have Fcont : ∀ s : ℝ, 0 ≤ s → ContinuousOn F (Icc 0 s) := by
    intro s hs
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := s)
      (f := f.velocity) (μ := volume) (by
        rw [uIcc_of_le hs]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp (velocity_integrable f hs))
    rwa [uIcc_of_le hs] at this
  have ψlip : LipschitzWith (Real.toNNReal L) ψ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun y => (hψ y).differentiableAt) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, (hψ y).deriv, Real.norm_eq_abs,
      Real.coe_toNNReal _ L0]
    exact hψL y
  have ψcont : Continuous ψ := ψlip.continuous
  have wmeas : ∀ s : ℝ, 0 ≤ s → AEStronglyMeasurable w (volume.restrict (Icc 0 s)) := by
    intro s hs
    have vm : AEMeasurable f.velocity (volume.restrict (Icc 0 s)) :=
      (f.locallySquareIntegrable s hs).aestronglyMeasurable.aemeasurable
    have Fm : AEMeasurable F (volume.restrict (Icc 0 s)) :=
      (Fcont s hs).aemeasurable measurableSet_Icc
    have rm : AEMeasurable (ramp t lam) (volume.restrict (Icc 0 s)) :=
      (ramp_lip l0).continuous.aemeasurable
    have p1 : AEMeasurable (fun u => ψ' (F u)) (volume.restrict (Icc 0 s)) :=
      hψm.comp_aemeasurable Fm
    have p0 : AEMeasurable (fun u => ψ (F u)) (volume.restrict (Icc 0 s)) :=
      ψcont.measurable.comp_aemeasurable Fm
    exact ((vm.mul (((rm.mul p1).const_mul δ).const_add 1)).add
      (((rampD_measurable t lam).aemeasurable.mul p0).const_mul δ)).aestronglyMeasurable
  have wbound : ∀ s : ℝ, |w s| ≤ (1 + δ * L) * |f.velocity s| + δ / lam := by
    intro s
    have a : |ramp t lam s * ψ' (F s)| ≤ L := by
      rw [abs_mul, abs_of_nonneg (ramp_nonneg _ _ _)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (ramp_le_one _ _ _)) (hψL _)
    have b : |1 + δ * (ramp t lam s * ψ' (F s))| ≤ 1 + δ * L := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_one, abs_mul, abs_of_pos δpos]
      have := mul_le_mul_of_nonneg_left a δpos.le
      linarith
    have c : |δ * (rampD t lam s * ψ (F s))| ≤ δ / lam := by
      rw [abs_mul, abs_of_pos δpos, abs_mul]
      have h1 := mul_le_mul (rampD_bound (t := t) (s := s) l0) (hψ1 (F s)) (abs_nonneg _)
        (by positivity : (0 : ℝ) ≤ 1 / lam)
      rw [mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 δpos.le
      rwa [mul_one_div] at h2
    simp only [hw]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ c)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  have wL : ∀ s : ℝ, 0 ≤ s → MemLp w 2 (volume.restrict (Icc 0 s)) := by
    intro s hs
    have base : MemLp (fun u => (1 + δ * L) * |f.velocity u| + δ / lam) 2
        (volume.restrict (Icc 0 s)) :=
      (((f.locallySquareIntegrable s hs).norm).const_mul (1 + δ * L)).add (memLp_const _)
    refine base.mono (wmeas s hs) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (wbound u) (le_abs_self _)
  have prim : ∀ s : ℝ, 0 ≤ s → G s = G 0 + ∫ u in (0 : ℝ)..s, w u := by
    intro s hs
    have Fac : AbsolutelyContinuousOnInterval F 0 s := by
      have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => f.pos 0) 0 s :=
        (LipschitzWith.const (f.pos 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      have i := (velocity_integrable f hs).absolutelyContinuousOnInterval_intervalIntegral
        (c := 0) left_mem_uIcc
      exact c.add i
    have rac : AbsolutelyContinuousOnInterval (ramp t lam) 0 s :=
      (ramp_lip l0).lipschitzOnWith.absolutelyContinuousOnInterval
    have Gac : AbsolutelyContinuousOnInterval G 0 s :=
      Fac.add ((rac.mul (lip_comp_ac ψlip Fac)).const_mul δ)
    have ftc := Gac.integral_deriv_eq_sub
    have same : (∫ u in (0 : ℝ)..s, deriv G u) = ∫ u in (0 : ℝ)..s, w u := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(velocity_integrable f hs).ae_hasDerivAt_integral,
        Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume lam,
        Measure.ae_ne volume (t - lam), Measure.ae_ne volume t, Measure.ae_ne volume s]
        with u hu n0 n1 n2 n3 ns hmem
      have mem : u ∈ uIcc (0 : ℝ) s := uIoc_subset_uIcc hmem
      have dF : HasDerivAt F (f.velocity u) u :=
        (hu mem 0 left_mem_uIcc).const_add (f.pos 0)
      have dr := ramp_deriv (t := t) l0 small n0 n1 n2 n3
      have dψ : HasDerivAt (fun x => ψ (F x)) (ψ' (F u) * f.velocity u) u :=
        (hψ (F u)).comp u dF
      have dG : HasDerivAt G (f.velocity u + δ * (rampD t lam u * ψ (F u)
          + ramp t lam u * (ψ' (F u) * f.velocity u))) u :=
        dF.add ((dr.mul dψ).const_mul δ)
      rw [dG.deriv]
      simp only [hw]; ring
    rw [← same, ftc]; ring
  set g : Path := ⟨G, w, wL, prim⟩ with hg
  have energy_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      energy g b - energy g a ≤ energy f b - energy f a + μ / 2 := by
    intro a b a0 ab bt
    have b0 : 0 ≤ b := le_trans a0 ab
    set c1 : ℝ := 3 * (δ * L) + 2 * (δ / lam) with hc1
    set c2 : ℝ := 2 * (δ / lam) with hc2
    have c10 : 0 ≤ c1 := by
      have a1 : 0 ≤ δ * L := mul_nonneg δpos.le L0
      have a2 : 0 ≤ δ / lam := div_nonneg δpos.le l0.le
      rw [hc1]; linarith
    have c20 : 0 ≤ c2 := by
      have a2 : 0 ≤ δ / lam := div_nonneg δpos.le l0.le
      rw [hc2]; linarith
    have point : ∀ s : ℝ, (w s) ^ 2 / 2
        ≤ (1 + c1) * ((f.velocity s) ^ 2 / 2) + c2 := by
      intro s
      have h := wbound s
      have sq : (w s) ^ 2 ≤ ((1 + δ * L) * |f.velocity s| + δ / lam) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have vv := sq_abs (f.velocity s)
      set v := |f.velocity s| with hv
      set A := δ * L with hA
      set B := δ / lam with hB
      have A0 : 0 ≤ A := mul_nonneg δpos.le L0
      have B0 : 0 ≤ B := div_nonneg δpos.le l0.le
      have v0 : 0 ≤ v := abs_nonneg _
      have e1 : ((1 + A) * v + B) ^ 2
          = (1 + A) ^ 2 * v ^ 2 + (1 + A) * B * (2 * v) + B ^ 2 := by ring
      have two : 2 * v ≤ v ^ 2 + 1 := by nlinarith only [sq_nonneg (v - 1)]
      have m := mul_le_mul_of_nonneg_left two (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + A) B0)
      have Asq : A ^ 2 ≤ A := by nlinarith only [A0, δL]
      have Bsq : B ^ 2 ≤ B := by nlinarith only [B0, δlam]
      have AB : A * B ≤ B := mul_le_of_le_one_left B0 δL
      have v2 : 0 ≤ v ^ 2 := sq_nonneg _
      have k1 := mul_le_mul_of_nonneg_right Asq v2
      have k2 := mul_le_mul_of_nonneg_right AB v2
      rw [← vv, hc1, hc2]
      nlinarith only [sq, e1, m, k1, k2, Bsq, AB, A0, B0, v2]
    have i1 := sq_integrable g a0 b0
    have i2 := sq_integrable f a0 b0
    have le : (∫ s in a..b, (w s) ^ 2 / 2)
        ≤ ∫ s in a..b, ((1 + c1) * ((f.velocity s) ^ 2 / 2) + c2) :=
      intervalIntegral.integral_mono_on ab i1
        ((i2.const_mul _).add intervalIntegrable_const) fun s _ => point s
    rw [intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← energy_sub f a0 b0] at le
    have eg : energy g b - energy g a = ∫ s in a..b, (w s) ^ 2 / 2 := energy_sub g a0 b0
    have fb : energy f b - energy f a ≤ E := by
      have h1 := energy_mono f b0 bt
      have h2 := energy_mono f le_rfl a0
      rw [energy_zero] at h2
      linarith
    have k1 := mul_le_mul_of_nonneg_left fb c10
    have k2 : (b - a) * c2 ≤ t * c2 := mul_le_mul_of_nonneg_right (by linarith) c20
    have total : c1 * E + t * c2 = δ * W := by
      rw [hc1, hc2, hW]; field_simp
    rw [eg]
    nlinarith only [le, k1, k2, total, δW]
  refine ⟨g, G0, Gt, ?_, fun a b a0 ab bt => ?_⟩
  · have h := energy_diff 0 t le_rfl ht.le le_rfl
    simp only [energy_zero, sub_zero] at h
    linarith
  have b0 : 0 ≤ b := le_trans a0 ab
  have bd (r' : Growth) (h : ∀ s y, 0 ≤ r' s y ∧ r' s y ≤ R)
      (s : ℝ) (_ : 0 ≤ s) (y : ℝ) : |r' s y| ≤ R :=
    abs_le.mpr ⟨by linarith [(h s y).1], (h s y).2⟩
  have ip := integrand_integrable pm (bd p pb) ht.le g
  have iq := integrand_integrable qm (bd q qb) ht.le f
  have sub : ∀ (z : Path) (r' : Growth), IntervalIntegrable (integrand r' t z) volume 0 t →
      ∀ c : ℝ, 0 ≤ c → c ≤ t → IntervalIntegrable (integrand r' t z) volume 0 c := by
    intro z r' h c c0 ct
    refine h.mono_set ?_
    rw [uIcc_of_le c0, uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl ct
  have at' : a ≤ t := le_trans ab bt
  have pab : IntervalIntegrable (integrand p t g) volume a b :=
    (sub g _ ip a a0 at').symm.trans (sub g _ ip b b0 bt)
  have qab : IntervalIntegrable (integrand q t f) volume a b :=
    (sub f _ iq a a0 at').symm.trans (sub f _ iq b b0 bt)
  have cp : cost p t g b - cost p t g a
      = ∫ s in a..b, integrand p t g s :=
    intervalIntegral.integral_interval_sub_left (sub g _ ip b b0 bt) (sub g _ ip a a0 at')
  have cq : cost q t f b - cost q t f a
      = ∫ s in a..b, integrand q t f s :=
    intervalIntegral.integral_interval_sub_left (sub f _ iq b b0 bt) (sub f _ iq a a0 at')
  -- the loss from the two ramps
  set loss : ℝ → ℝ := fun s =>
    (Ioo (0 : ℝ) lam).indicator (fun _ => R) s + (Ioo (t - lam) t).indicator (fun _ => R) s
    with hloss
  have ind : ∀ c d : ℝ, Integrable ((Ioo c d).indicator fun _ : ℝ => R) volume := by
    intro c d
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  have lossint : Integrable loss volume := (ind _ _).add (ind _ _)
  have lossnn : ∀ s, 0 ≤ loss s := fun s =>
    add_nonneg (indicator_nonneg (fun _ _ => hR) _) (indicator_nonneg (fun _ _ => hR) _)
  have lossbound : (∫ s in a..b, loss s) ≤ 2 * R * lam := by
    rw [intervalIntegral.integral_of_le ab]
    refine le_trans (setIntegral_le_integral lossint (Eventually.of_forall lossnn)) ?_
    rw [integral_add (ind _ _) (ind _ _), integral_indicator_const _ measurableSet_Ioo,
      integral_indicator_const _ measurableSet_Ioo]
    rw [Real.volume_real_Ioo_of_le l0.le, Real.volume_real_Ioo_of_le (by linarith)]
    simp only [smul_eq_mul]
    nlinarith only []
  have iw := sq_integrable g a0 b0
  have iv := sq_integrable f a0 b0
  have iloss : IntervalIntegrable loss volume a b := lossint.intervalIntegrable
  have point : ∀ᵐ s ∂volume.restrict (Icc a b), integrand p t g s
      ≤ integrand q t f s
        + (((g.velocity s) ^ 2 / 2 - (f.velocity s) ^ 2 / 2) + loss s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ)),
      ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs n0 nt
    have s0 : 0 < s := lt_of_le_of_ne (le_trans a0 hs.1) (Ne.symm n0)
    have st : s < t := lt_of_le_of_ne (le_trans hs.2 bt) nt
    have growth : q (t - s) (f.pos s) - loss s ≤ p (t - s) (g.pos s) := by
      by_cases left : s < lam
      · have : loss s ≥ R := by
          simp only [hloss]
          rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) lam from ⟨s0, left⟩)]
          exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hR) _)
        linarith [(qb (t - s) (f.pos s)).2, (pb (t - s) (g.pos s)).1]
      by_cases right : t - lam < s
      · have : loss s ≥ R := by
          simp only [hloss]
          rw [indicator_of_mem (show s ∈ Ioo (t - lam) t from ⟨right, st⟩)]
          exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => hR) _)
        linarith [(qb (t - s) (f.pos s)).2, (pb (t - s) (g.pos s)).1]
      have one := ramp_one (t := t) l0 (not_lt.mp left) (not_lt.mp right)
      have e : g.pos s = f.pos s + δ * ψ (f.pos s) := by
        show G s = _
        simp only [hG, one, one_mul, ← Fpos s s0.le]
      rw [e]
      linarith [key (t - s) (f.pos s), lossnn s]
    unfold integrand
    linarith
  have mono := intervalIntegral.integral_mono_ae_restrict ab pab
    (qab.add ((iw.sub iv).add iloss)) point
  rw [intervalIntegral.integral_add qab ((iw.sub iv).add iloss),
    intervalIntegral.integral_add (iw.sub iv) iloss, intervalIntegral.integral_sub iw iv,
    ← energy_sub g a0 b0, ← energy_sub f a0 b0] at mono
  have en := energy_diff a b a0 ab bt
  have : 2 * R * lam ≤ μ / 2 := by
    have : 0 ≤ lam := l0.le
    nlinarith only [lR, this, hR]
  rw [cp, cq]
  linarith


/-- A version of the shift lemma for rates independent of time. -/
theorem shift_path {ψ ψ' : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (hψ : ∀ y, HasDerivAt ψ (ψ' y) y) (hψm : Measurable ψ') (hψ1 : ∀ y, |ψ y| ≤ 1)
    (hψL : ∀ y, |ψ' y| ≤ L) {t R E μ δ0 : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hμ : 0 < μ) (hδ0 : 0 < δ0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ0 ∧
      ∀ q p : ℝ → ℝ, Measurable q → Measurable p → (∀ y, 0 ≤ q y ∧ q y ≤ R) →
        (∀ y, 0 ≤ p y ∧ p y ≤ R) → (∀ y, q y ≤ p (y + δ * ψ y)) →
        ∀ f : Path, energy f t ≤ E →
          ∃ g : Path, g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧ energy g t ≤ E + μ ∧
            ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
              cost (fun _ y => p y) t g b - cost (fun _ y => p y) t g a
                ≤ cost (fun _ y => q y) t f b - cost (fun _ y => q y) t f a + μ := by
  obtain ⟨δ, hδ, hδ0', H⟩ := shift_growth_path L0 hψ hψm hψ1 hψL ht hR hE hμ hδ0
  exact ⟨δ, hδ, hδ0', fun q p hq hp qb pb key =>
    H (fun _ y => q y) (fun _ y => p y) (hq.comp measurable_snd) (hp.comp measurable_snd)
      (fun _ => qb) (fun _ => pb) (fun _ => key)⟩

end

end Lip2105

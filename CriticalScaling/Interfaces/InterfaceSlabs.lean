import CriticalScaling.Interfaces.InterfaceSlabFields

/-! Continuous envelopes and the critical limit across finitely many time slabs. -/

namespace Lip2105

open Set MeasureTheory OMA.S_arxiv_2105_06985
open scoped NNReal ENNReal

/-- Each active slab has its own geometry. A coarse exceptional set allows
its field to join continuously to the fields on the neighboring slabs. -/
theorem separated_slabs_window {J : Type*} [Fintype J] [Nonempty J]
    {ι : J → Type*} [∀ i, Fintype (ι i)] {r : Growth} {r0 R t x E μ : ℝ}
    (a₀ b₀ : J → ℝ)
    (disj : Pairwise fun i j => Disjoint (Ioo (a₀ i) (b₀ i)) (Ioo (a₀ j) (b₀ j)))
    (cover : ∀ s ∈ Icc 0 t, ∃ i, s ∈ Icc (a₀ i) (b₀ i))
    (charts : ∀ i, SeparatedInterfaceChart r (Icc (a₀ i) (b₀ i)) (ι i)
      (Icc (-(|x| + 2 * E * t + 5)) (|x| + 2 * E * t + 5)))
    (hr : Measurable (Function.uncurry r))
    (r00 : 0 < r0) (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (ht : 0 < t) (hE : 0 ≤ E) (hμ : 0 < μ) :
    ∃ lo hi : Growth, Continuous (Function.uncurry lo) ∧ Continuous (Function.uncurry hi) ∧
      (∀ s y, r0 ≤ lo s y ∧ lo s y ≤ r s y ∧ r s y ≤ hi s y ∧ hi s y ≤ R) ∧
      PathCostTransfer hi r t x E μ ∧ PathCostTransfer r lo t x E μ := by
  classical
  have R0 : 0 ≤ R := r00.le.trans ((rb 0 0).1.trans (rb 0 0).2)
  let e := μ / (16 * (t + 1))
  let ξ := μ / (8 * (E + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let cuts : Finset ℝ := insert 0 (insert t
    ((Finset.univ.image (fun i => t - a₀ i)) ∪ Finset.univ.image (fun i => t - b₀ i)))
  let c := μ / (16 * ((cuts.card : ℝ) + 1) * (R + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨_, U, hU, hVol, _, _, _, outside⟩ :=
    exists_partition_ramp cuts ⟨0, by simp [cuts]⟩ hc
  let S := U ∩ Icc 0 t
  have hS : MeasurableSet S := hU.inter measurableSet_Icc
  have hSize : (volume S).toReal * R ≤ μ / 8 := by
    have hv : volume S ≤ (cuts.card : ℝ≥0∞) * ENNReal.ofReal (2*c) :=
      (measure_mono inter_subset_left).trans hVol
    have hf : (cuts.card : ℝ≥0∞) * ENNReal.ofReal (2*c) ≠ ⊤ := by finiteness
    have h := ENNReal.toReal_mono hf hv
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
    have h1 := mul_le_mul_of_nonneg_right h R0
    have h2 : c * (16 * ((cuts.card : ℝ) + 1) * (R + 1)) = μ := by
      dsimp [c]
      field_simp
    have h3 := mul_nonneg hc.le (show 0 ≤ (cuts.card : ℝ) + R + 1 by positivity)
    linarith only [h1,h2,h3]
  have hFields (i : J) := chart_displacement_field (charts i) he
  choose Ai Ki hAi hAiB hAi1 hdir using hFields
  let Mi (i : J) : ℝ≥0 := Fintype.card (ι i)
  obtain ⟨A, L, hA, hAb, patch⟩ := patch_slab_fields a₀ b₀ disj Ai Ki Mi hAi
    (fun i s y => by simpa only [Mi, NNReal.coe_natCast] using hAiB i s y) hc
  let M : ℝ := Fintype.card (Σ i, ι i)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMbound (s y : ℝ) : |A s y| ≤ M := by
    simpa only [M, Mi, Fintype.card_sigma, NNReal.coe_natCast, Nat.cast_sum] using hAb s y
  let G : ℝ≥0 := Finset.univ.sup fun i => (charts i).speed
  have speed (i : J) : (charts i).speed ≤ G :=
    Finset.le_sup (f := fun j : J => (charts j).speed) (Finset.mem_univ i)
  let ρ := Finset.univ.inf' Finset.univ_nonempty fun i => (charts i).spacing
  have hρ : 0 < ρ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : J => (charts i).spacing)
    change 0 < Finset.univ.inf' Finset.univ_nonempty (fun i => (charts i).spacing)
    rw [hi]
    exact (charts i).spacing_pos
  have hρi (i : J) : ρ ≤ (charts i).spacing := Finset.inf'_le _ (Finset.mem_univ i)
  let B := |x| + 2 * E * t + 5
  let K := Icc (0 : ℝ) t ×ˢ Icc (-B) B
  let Q (q : Σ i, ι i → Bool) := (charts q.1).ext q.2
  obtain ⟨ell, hell, uniform⟩ := finite_uniform_oscillation Q (fun q => (charts q.1).ext_cont q.2)
    (K := K) (isCompact_Icc.prod isCompact_Icc) he
  let F := (1 + 1 / ξ) * (2 * (L : ℝ)^2 * (t + 2 * E) + 4 * (M + 1)^2) + 4 * R + 1
  have hF : 0 < F := by dsimp [F]; positivity
  let δ := min (min (1 / 4) (ρ / 16)) (min (ell / 8) (min c (μ / (4 * F))))
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) (div_pos hρ (by norm_num)))
    (lt_min (by positivity) (lt_min hc (by positivity)))
  have hδ1 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδsep : δ ≤ ρ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδuni : δ ≤ ell / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδrest : δ ≤ min c (μ / (4 * F)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδF := hδrest.trans (min_le_right c (μ / (4 * F)))
  have hδc := hδrest.trans (min_le_left c (μ / (4 * F)))
  let w := δ ^ 2
  let τ := min (δ / 4) (μ * w / (8 * (M + 1) * (t + 1) * (R + 1)))
  have hw : 0 < w := sq_pos_of_pos hδ
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : τ ≤ δ / 4 := min_le_left _ _
  have hτbud : τ ≤ μ * w / (8 * (M + 1) * (t + 1) * (R + 1)) := min_le_right _ _
  let b := τ / (1 + (G : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbτ : b ≤ τ := div_le_self hτ.le (by linarith only [G.coe_nonneg])
  have hτeq : τ = (1 + (G : ℝ)) * b := by
    have h1 : (0 : ℝ) < 1 + (G : ℝ) := by positivity
    dsimp only [b]
    field_simp
  let m := Real.toNNReal ((R - r0 + 1) / b)
  have hRR := (rb 0 0).1.trans (rb 0 0).2
  have hmReal : (m : ℝ) = (R - r0 + 1) / b :=
    Real.coe_toNNReal _ (div_nonneg (by linarith only [hRR]) hb.le)
  have hmpos : 0 < (m : ℝ) := by rw [hmReal]; exact div_pos (by linarith only [hRR]) hb
  have hm : 0 < m := by exact_mod_cast hmpos
  have hrad : (R - r0 + 1) / (m : ℝ) = b := by
    rw [hmReal]
    field_simp
  obtain ⟨l, u, hl, hu, order, lower, upper⟩ := lipschitz_envelopes
    (fun p : ℝ × ℝ => rb p.1 p.2) hm
  rw [hrad] at upper lower
  let lo : Growth := fun s y => l (s, y)
  let hi : Growth := fun s y => u (s, y)
  let D : Growth := fun s y => A (t - s) y
  have hD : LipschitzWith L (Function.uncurry D) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h := hA.dist_le_mul (t - p.1, p.2) (t - q.1, q.2)
    have heq : dist (t - p.1, p.2) (t - q.1, q.2) = dist p q := by
      have h : dist (t - p.1) (t - q.1) = dist p.1 q.1 := by
        rw [Real.dist_eq, Real.dist_eq,
          show t - p.1 - (t - q.1) = -(p.1 - q.1) by ring, abs_neg]
      simpa only [Prod.dist_eq] using congrArg (fun a => max a (dist p.2 q.2)) h
    rw [heq] at h
    exact h
  have hlo : Continuous (Function.uncurry lo) := hl.continuous
  have hhi : Continuous (Function.uncurry hi) := hu.continuous
  refine ⟨lo, hi, hlo, hhi, fun s y => order (s, y), ?_⟩
  let times : Finset ℝ := {0, t}
  have n2 : times.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have n2r : (times.card : ℝ) ≤ 2 := by exact_mod_cast n2
  let γ (j : Σ i, ι i) (s : ℝ) := (charts j.1).curve j.2 (t - s)
  apply transfers_of_interface_field_with_exceptions (γ := γ) (A := D) (δ := δ) (ξ := ξ) (b := τ)
    (w := w) (M := M) (d := e + 2 * e)
    (fun j => (((charts j.1).curve_lip j.2).continuous.comp (continuous_const.sub continuous_id)).measurable)
    hS inter_subset_right times (by simp [times]) (by simp [times]) hD hM (fun s y => hMbound (t - s) y)
    hδ hw hτ.le ht.le hξ (by positivity) r00.le hr hlo.measurable hhi.measurable
    (fun s y => order (s, y))
  · intro v hv good margin y hy a ha away
    let s := t - v
    let z := y + δ * A s y + a
    have hs : s ∈ Icc 0 t := ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
    obtain ⟨i, hiSlab⟩ := cover s hs
    let C := charts i
    have vOutside : v ∉ U := fun h => good ⟨h, hv⟩
    have gap := (outside v vOutside).2.2
    have leftCut : t - a₀ i ∈ cuts := by simp [cuts]
    have rightCut : t - b₀ i ∈ cuts := by simp [cuts]
    have lmargin : a₀ i + c < s := by
      have h := gap (t - a₀ i) leftCut
      have hl : v - (t - a₀ i) ≤ 0 := by dsimp [s] at hiSlab; linarith only [hiSlab.1]
      rw [abs_of_nonpos hl] at h
      dsimp [s]
      linarith only [h]
    have rmargin : s + c < b₀ i := by
      have h := gap (t - b₀ i) rightCut
      have hl : 0 ≤ v - (t - b₀ i) := by dsimp [s] at hiSlab; linarith only [hiSlab.2]
      rw [abs_of_nonneg hl] at h
      dsimp [s]
      linarith only [h]
    have agrees : A s y = Ai i s y := patch i s y lmargin.le (by linarith only [rmargin])
    have hA1 : |A s y| ≤ 1 := by rw [agrees]; exact hAi1 i s hiSlab y
    have hδsep_i : δ ≤ C.spacing / 16 := hδsep.trans (by
      exact div_le_div_of_nonneg_right (hρi i) (by norm_num))
    let τi := (1 + (C.speed : ℝ)) * b
    have hτi : τi ≤ τ := by
      rw [hτeq]
      apply mul_le_mul_of_nonneg_right _ hb.le
      have h : (C.speed : ℝ) ≤ (G : ℝ) := by exact_mod_cast speed i
      linarith only [h]
    have away_i (j : ι i) : τi < |z - C.curve j s| :=
      hτi.trans_lt (away ⟨i,j⟩)
    have hv0 := margin 0 (by simp [times])
    have hvt := margin t (by simp [times])
    rw [sub_zero, abs_of_nonneg hv.1] at hv0
    rw [abs_of_nonpos (sub_nonpos.mpr hv.2)] at hvt
    have hslo : δ < s := by change δ < t - v; linarith only [hvt]
    have hshi : s + δ < t := by change t - v + δ < t; linarith only [hv0]
    have hab : a < δ / 2 := by
      have h := ha.2
      change a < δ^2 at h
      nlinarith only [h, mul_nonneg hδ.le (show 0 ≤ 1 / 4 - δ by linarith), hδ]
    have shift : |z - y| ≤ δ + a := by
      rw [show z - y = δ * A s y + a by dsimp [z]; ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hδ, abs_of_pos ha.1]
        linarith only [mul_le_mul_of_nonneg_left hA1 hδ.le])
    have hbsmall : b ≤ δ / 4 := hbτ.trans hτδ
    have hyB : |y| ≤ B - 4 := by
      have heD : |y - x| ≤ (y - x)^2 + 1 := by
        have h := sq_nonneg (|y - x| - 1 / 2)
        nlinarith only [h, sq_abs (y - x)]
      have h := abs_sub_le y x 0
      rw [sub_zero, sub_zero] at h
      dsimp [B]
      linarith only [h, heD, hy]
    have ball {p : ℝ × ℝ} {j : ℝ} (h : dist p (s, j) ≤ b) :
        |p.1 - s| ≤ b ∧ |p.2 - j| ≤ b := by
      simpa only [Prod.dist_eq, max_le_iff, Real.dist_eq] using h
    have pts {p : ℝ × ℝ} (hp : dist p (s, y) ≤ b ∨ dist p (s, z) ≤ b) :
        p ∈ K ∧ dist p (s, y) ≤ b + δ + a := by
      have zdist : dist (s, z) (s, y) ≤ δ + a := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact shift
      have ht : |p.1 - s| ≤ b := hp.elim (fun h => (ball h).1) fun h => (ball h).1
      have hdist : dist p (s, y) ≤ b + δ + a := by
        rcases hp with hl | hr
        · linarith only [hl, hδ, ha.1]
        · linarith only [dist_triangle p (s,z) (s,y), hr, zdist]
      have hsp : |p.2 - y| ≤ b + δ + a := by
        simpa only [Prod.dist_eq, max_le_iff, Real.dist_eq] using
          (show dist p.2 y ≤ b + δ + a from (le_max_right _ _).trans hdist)
      have hy1 := abs_sub_le p.2 y 0
      rw [sub_zero, sub_zero] at hy1
      have hY : |p.2| ≤ B := by linarith only [hy1, hsp, hyB, hbsmall, hδ1, hab]
      obtain ⟨hYl, hYr⟩ := abs_le.mp hY
      obtain ⟨ht1, ht2⟩ := abs_le.mp ht
      exact ⟨⟨⟨by linarith only [ht1, hslo, hbsmall, hδ],
        by linarith only [ht2, hshi, hbsmall, hδ]⟩, ⟨hYl, hYr⟩⟩, hdist⟩
    have sample_in_slab {p : ℝ × ℝ} (hp : dist p (s, y) ≤ b ∨ dist p (s, z) ≤ b) :
        p.1 ∈ interior (Icc (a₀ i) (b₀ i)) := by
      have ht : |p.1 - s| ≤ b := hp.elim (fun h => (ball h).1) fun h => (ball h).1
      obtain ⟨h1,h2⟩ := abs_le.mp ht
      rw [interior_Icc]
      exact ⟨by linarith only [h1, lmargin, hbsmall, hδc, hδ],
        by linarith only [h2, rmargin, hbsmall, hδc, hδ]⟩
    change u (s, y) ≤ l (s, z) + (e + 2 * e)
    have cmp : u (s, y) ≤ l (s, z) + e + 2 * e := by
      apply separated_local_envelope_comparison (γ := C.curve) (Q := C.ext)
        (r := Function.uncurry r) (ρ := C.spacing) (η := e)
        hδ ha.1.le hab hb.le (τ := τi) rfl (by linarith only [hτi,hτδ,hδ])
        (by linarith only [hδsep_i,C.spacing_pos]) he.le he.le C.curve_lip
        (C.separated s hiSlab) shift away_i (upper (s,y)) (lower (s,z))
      · exact fun p hp => C.upper p (sample_in_slab (Or.inl hp)) ((pts (Or.inl hp)).1.2)
      · exact fun p hp hne σ hσ => C.lower p (sample_in_slab (Or.inr hp)) ((pts (Or.inr hp)).1.2) hne σ hσ
      · intro σ p q hp hq
        obtain ⟨hpk, hpq⟩ := pts hp
        have hq' : q.1 = s ∧ |q.2 - y| ≤ 3 * δ := by
          rcases hq with rfl | ⟨j, hj, rfl⟩
          · exact ⟨rfl, by rw [sub_self, abs_zero]; linarith only [hδ]⟩
          · exact ⟨rfl, by simpa only [abs_sub_comm] using hj⟩
        have hqd : dist (s,y) q ≤ 3 * δ := by
          rw [Prod.dist_eq, ← hq'.1, dist_self, max_le_iff]
          exact ⟨by linarith only [hδ], by simpa only [Real.dist_eq, abs_sub_comm] using hq'.2⟩
        have hqY := abs_sub_le q.2 y 0
        rw [sub_zero, sub_zero] at hqY
        have hqB : |q.2| ≤ B := by linarith only [hqY,hq'.2,hyB,hδ1]
        apply uniform ⟨i,σ⟩ p q hpk ⟨hq'.1 ▸ hs, abs_le.mp hqB⟩
        linarith only [dist_triangle p (s,y) q, hpq, hqd, hbsmall, hab, hδuni, hδ]
      · intro j hj h
        have h4 : |y - C.curve j s| ≤ C.spacing / 4 := by linarith only [hj,hδsep_i,C.spacing_pos]
        rw [show z = y + δ * A s y + a from rfl, agrees, (hdir i s hiSlab y j h4).1 h, mul_one]
      · intro j hj h
        have h4 : |y - C.curve j s| ≤ C.spacing / 4 := by linarith only [hj,hδsep_i,C.spacing_pos]
        rw [show z = y + δ * A s y + a from rfl, agrees, (hdir i s hiSlab y j h4).2 h]
        ring
    linarith only [cmp]
  · have hξE : ξ * E ≤ μ / 8 := by
      have h : ξ * (8 * (E+1)) = μ := by dsimp [ξ]; field_simp
      nlinarith only [h,hξ]
    have hte : t * (e + 2 * e) ≤ μ / 4 := by
      have h : e * (16 * (t+1)) = μ := by dsimp [e]; field_simp
      nlinarith only [h,he,ht]
    have hwδ : w / δ ≤ 1 := by
      change δ^2 / δ ≤ 1
      rw [pow_two, mul_div_cancel_right₀ _ hδ.ne']
      linarith only [hδ1]
    have δsq : δ^2 ≤ δ := by
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith only [hδ1])]
    have a1 : 2 * (δ * (L : ℝ))^2 * (t+2*E) ≤ δ * (2 * (L : ℝ)^2 * (t+2*E)) := by
      have h := mul_le_mul_of_nonneg_right δsq (show 0 ≤ 2 * (L : ℝ)^2 * (t+2*E) by positivity)
      linarith only [h]
    have a2 : (M + w/δ)^2 * ((times.card : ℝ) * (2*δ)) ≤ δ * (4 * (M+1)^2) := by
      have h1 := pow_le_pow_left₀ (add_nonneg hM (div_nonneg hw.le hδ.le))
        (add_le_add_right hwδ M) 2
      have h2 := mul_le_mul_of_nonneg_right n2r (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le)
      have h3 := mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg times.card)
        (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le)) (sq_nonneg (M + 1))
      linarith only [h3]
    have a3 : ((times.card : ℝ) * (2*δ)) * R ≤ δ * (4*R) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n2r
        (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hδ.le)) R0
      linarith only [h]
    have a4 : (1 + 1/ξ) * (2 * (δ * (L : ℝ))^2 * (t+2*E) +
        (M + w/δ)^2 * ((times.card : ℝ) * (2*δ))) + ((times.card : ℝ) * (2*δ)) * R ≤ μ/4 := by
      have h := mul_le_mul_of_nonneg_left (add_le_add a1 a2)
        (show 0 ≤ 1 + 1/ξ by positivity)
      have h4 := (le_div_iff₀ (show 0 < 4 * F by positivity)).mp hδF
      dsimp only [F] at h4
      linarith only [h, a3, h4, hδ]
    have htube : (M * (2 * τ) * t) / w * R ≤ μ / 4 := by
      have hQ : 0 < 8 * (M+1) * (t+1) * (R+1) := by positivity
      have hQ' : τ * (8 * (M+1) * (t+1) * (R+1)) ≤ μ * w :=
        (le_div_iff₀ hQ).mp hτbud
      have hle : M*t*R ≤ (M+1)*(t+1)*(R+1) := by gcongr <;> linarith
      have hn := mul_le_mul_of_nonneg_left hle hτ.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hw]
      linarith only [hn,hQ']
    change ξ * E + (1+1/ξ) * (2 * (δ * (L : ℝ))^2 * (t+2*E) +
      (M+w/δ)^2 * ((times.card : ℝ)*(2*δ))) +
      (t * (e + 2 * e) + ((times.card : ℝ)*(2*δ) + (M*(2*τ)*t)/w + (volume S).toReal)*R) ≤ μ
    linarith only [hξE,hte,a4,htube,hSize,hμ]

/-- The rate can use different finite collections of interfaces on different
bounded observation windows and different slabs. -/
def HasSeparatedTimeSlabs (r : Growth) : Prop :=
  ∀ t radius : ℝ, 0 < t → 0 < radius →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (ι : J → Type) (_ : ∀ i, Fintype (ι i)) (a b : J → ℝ),
      (Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      (∀ s ∈ Icc 0 t, ∃ i, s ∈ Icc (a i) (b i)) ∧
      (∀ i, Nonempty (SeparatedInterfaceChart r (Icc (a i) (b i)) (ι i) (Icc (-radius) radius)))

theorem path_sandwich_of_separated_time_slabs {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (atlas : HasSeparatedTimeSlabs r) :
    GrowthPathSandwich r r0 R := by
  classical
  intro t x E μ ht hE hμ
  let radius := |x| + 2 * E * t + 5
  have hR : 0 < radius := by dsimp [radius]; positivity
  obtain ⟨J, hJ, hnJ, ι, hι, a, b, hd, hcover, C⟩ := atlas t radius ht hR
  exact separated_slabs_window a b hd hcover (fun i => (C i).some) hr r00 rb ht hE hμ

/-- The critical formula for finitely many time slabs on each bounded
observation window, with arbitrary changes at the slab endpoints. -/
theorem piecewise_separated_interfaces_solution {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (r00 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R) (atlas : HasSeparatedTimeSlabs r) :
    Conclusion r :=
  path_sandwich_solution hr r00 rb (path_sandwich_of_separated_time_slabs hr r00 rb atlas)

end Lip2105

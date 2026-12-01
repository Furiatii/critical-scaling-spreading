import CriticalScaling.Model.Kernel

/-! Removing energy concentrations: a weakly viable path whose cost misses strict viability
only by a small energy term can be turned into a strictly viable one, by replacing finitely
many stretches with straight lines. No compactness is used. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- Kinetic energy of a path up to time `s`. -/
def energy (z : Path) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, (z.velocity u) ^ 2 / 2

lemma sq_integrable (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => (z.velocity u) ^ 2 / 2) volume a b := by
  have base : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun u => (z.velocity u) ^ 2 / 2) volume 0 c := by
    intro c hc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc]
    exact ((z.locallySquareIntegrable c hc).integrable_sq).div_const 2
  exact (base a ha).symm.trans (base b hb)

lemma vel_integrable (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable z.velocity volume a b :=
  (velocity_integrable z ha).symm.trans (velocity_integrable z hb)

lemma energy_sub (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    energy z b - energy z a = ∫ u in a..b, (z.velocity u) ^ 2 / 2 :=
  intervalIntegral.integral_interval_sub_left (sq_integrable z le_rfl hb)
    (sq_integrable z le_rfl ha)

lemma energy_mono (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    energy z a ≤ energy z b := by
  have h := energy_sub z ha (le_trans ha hab)
  have nn : 0 ≤ ∫ u in a..b, (z.velocity u) ^ 2 / 2 :=
    intervalIntegral.integral_nonneg hab fun u _ => by positivity
  linarith

lemma energy_zero (z : Path) : energy z 0 = 0 := by simp [energy]

lemma pos_sub (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    z.pos b - z.pos a = ∫ u in a..b, z.velocity u := by
  rw [z.primitive b hb, z.primitive a ha, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left (velocity_integrable z hb)
    (velocity_integrable z ha)

/-- Cauchy–Schwarz: displacement is controlled by energy and duration. -/
lemma disp_sq (z : Path) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (z.pos b - z.pos a) ^ 2 ≤ 2 * (energy z b - energy z a) * (b - a) := by
  have hb : 0 ≤ b := le_trans ha hab
  rcases eq_or_lt_of_le hab with rfl | lt
  · simp
  have len : 0 < b - a := sub_pos.mpr lt
  set m := (z.pos b - z.pos a) / (b - a) with hm
  have iv := vel_integrable z ha hb
  have isq := sq_integrable z ha hb
  have nn : 0 ≤ ∫ u in a..b, ((z.velocity u) ^ 2 / 2 - m * z.velocity u + m ^ 2 / 2) := by
    refine intervalIntegral.integral_nonneg hab fun u _ => ?_
    nlinarith only [sq_nonneg (z.velocity u - m)]
  rw [intervalIntegral.integral_add (isq.sub (iv.const_mul m)) intervalIntegrable_const,
    intervalIntegral.integral_sub isq (iv.const_mul m), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← energy_sub z ha hb,
    ← pos_sub z ha hb] at nn
  have e : z.pos b - z.pos a = m * (b - a) := by rw [hm]; field_simp
  rw [e] at nn ⊢
  have := mul_le_mul_of_nonneg_right
    (show m ^ 2 * (b - a) / 2 ≤ energy z b - energy z a by nlinarith only [nn]) len.le
  nlinarith only [this]

/-- Around a short interval there is a longer one whose chord costs little energy. -/
lemma good_window {t κ R E : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    ∃ ℓ > 0, ∀ u : Path, energy u t ≤ E → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a < ℓ →
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ a ∧ b ≤ q ∧ q ≤ t ∧ p < q ∧ R * (q - p) ≤ κ / 8 ∧
        (u.pos q - u.pos p) ^ 2 / (2 * (q - p)) ≤ κ / 8 := by
  set M : ℝ := 96 * E / κ + 1 with hM
  set N : ℕ := ⌈32 * E / κ⌉₊ + 1 with hN
  have M1 : 1 ≤ M := by
    have : 0 ≤ 96 * E / κ := div_nonneg (by linarith) hκ.le
    linarith
  have M0 : 0 < M := lt_of_lt_of_le one_pos M1
  have MN : 0 < M ^ N := pow_pos M0 N
  have Npos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set ℓ : ℝ := min (t / (2 * M ^ N)) (κ / (24 * (R + 1) * M ^ N)) with hℓ
  have ℓ0 : 0 < ℓ :=
    lt_min (div_pos ht (by positivity)) (div_pos hκ (by positivity))
  refine ⟨ℓ, ℓ0, fun u hu a b a0 ab bt short => ?_⟩
  set ρ : ℕ → ℝ := fun k => ℓ * M ^ k with hρ
  have ρℓ : ∀ k, ℓ ≤ ρ k := fun k => le_mul_of_one_le_right ℓ0.le (one_le_pow₀ M1)
  have ρpos : ∀ k, 0 < ρ k := fun k => lt_of_lt_of_le ℓ0 (ρℓ k)
  have ρmono : ∀ i j : ℕ, i ≤ j → ρ i ≤ ρ j := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ M1 hij) ℓ0.le
  have ρN : ρ N ≤ t / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M ^ N)).mp
      (show ℓ ≤ t / (2 * M ^ N) from min_le_left _ _)
    simp only [hρ]; nlinarith only [h]
  have ρR : 24 * (R + 1) * ρ N ≤ κ := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * (R + 1) * M ^ N)).mp
      (show ℓ ≤ κ / (24 * (R + 1) * M ^ N) from min_le_right _ _)
    simp only [hρ]; nlinarith only [h]
  set lo : ℕ → ℝ := fun k => max 0 (a - ρ k) with hlo
  set hi : ℕ → ℝ := fun k => min t (b + ρ k) with hhi
  have lo0 : ∀ k, 0 ≤ lo k := fun k => le_max_left _ _
  have loa : ∀ k, lo k ≤ a := fun k => max_le a0 (by linarith [ρpos k])
  have bhi : ∀ k, b ≤ hi k := fun k => le_min bt (by linarith [ρpos k])
  have hit : ∀ k, hi k ≤ t := fun k => min_le_left _ _
  have lohi : ∀ k, lo k ≤ hi k := fun k => le_trans (loa k) (le_trans ab (bhi k))
  have lomono : ∀ i j : ℕ, i ≤ j → lo j ≤ lo i := fun i j hij =>
    max_le_max le_rfl (by linarith [ρmono i j hij])
  have himono : ∀ i j : ℕ, i ≤ j → hi i ≤ hi j := fun i j hij =>
    min_le_min le_rfl (by linarith [ρmono i j hij])
  set g : ℕ → ℝ := fun k => energy u (hi k) - energy u (lo k) with hg
  have g0 : 0 ≤ g 0 := sub_nonneg.mpr (energy_mono u (lo0 0) (lohi 0))
  have gN : g N ≤ E := by
    have h1 := energy_mono u (le_trans (lo0 N) (lohi N)) (hit N)
    have h2 := energy_mono u le_rfl (lo0 N)
    rw [energy_zero] at h2
    simp only [hg]; linarith
  have pigeon : ∃ k < N, g (k + 1) - g k ≤ E / N := by
    by_contra h
    push Not at h
    have ne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have s : (∑ _k ∈ Finset.range N, E / (N : ℝ))
        < ∑ k ∈ Finset.range N, (g (k + 1) - g k) :=
      Finset.sum_lt_sum_of_nonempty ne fun k hk => h k (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub g, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
    have e : (N : ℝ) * (E / N) = E := by field_simp
    linarith
  obtain ⟨k, kN, hk⟩ := pigeon
  set p := lo (k + 1) with hp
  set q := hi (k + 1) with hq
  set p' := lo k with hp'
  set q' := hi k with hq'
  have pp : p ≤ p' := lomono k (k + 1) (Nat.le_succ _)
  have qq : q' ≤ q := himono k (k + 1) (Nat.le_succ _)
  have p'q' : p' ≤ q' := lohi k
  have p0 : 0 ≤ p := lo0 _
  have p'0 : 0 ≤ p' := lo0 _
  have q'0 : 0 ≤ q' := le_trans p'0 p'q'
  have next : ρ (k + 1) = M * ρ k := by simp only [hρ]; rw [pow_succ]; ring
  have ρk1 : ρ (k + 1) ≤ ρ N := ρmono _ _ kN
  have long : ρ (k + 1) ≤ q - p := by
    have half : ρ (k + 1) ≤ t / 2 := le_trans ρk1 ρN
    have r0 := (ρpos (k + 1)).le
    simp only [hp, hq, hlo, hhi]
    rcases le_total 0 (a - ρ (k + 1)) with h1 | h1 <;>
      rcases le_total t (b + ρ (k + 1)) with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2]; linarith
    · rw [max_eq_right h1, min_eq_right h2]; linarith
    · rw [max_eq_left h1, min_eq_left h2]; linarith
    · rw [max_eq_left h1, min_eq_right h2]; linarith
  have pq : p < q := by linarith [ρpos (k + 1)]
  have width : q - p ≤ 3 * ρ N := by
    have h1 : a - ρ (k + 1) ≤ p := le_max_right _ _
    have h2 : q ≤ b + ρ (k + 1) := min_le_right _ _
    linarith [ρℓ N]
  have inner : q' - p' ≤ 3 * ρ k := by
    have h1 : a - ρ k ≤ p' := le_max_right _ _
    have h2 : q' ≤ b + ρ k := min_le_right _ _
    linarith [ρℓ k]
  refine ⟨p, q, p0, loa _, bhi _, hit _, pq, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left width hR
    have h2 : 0 ≤ ρ N := (ρpos N).le
    nlinarith only [h1, ρR, h2]
  set dl := u.pos p' - u.pos p with hdl
  set dm := u.pos q' - u.pos p' with hdm
  set dr := u.pos q - u.pos q' with hdr
  set el := energy u p' - energy u p with hel
  set er := energy u q - energy u q' with her
  have el0 : 0 ≤ el := sub_nonneg.mpr (energy_mono u p0 pp)
  have er0 : 0 ≤ er := sub_nonneg.mpr (energy_mono u q'0 qq)
  have Dl := disp_sq u p0 pp
  have Dm := disp_sq u p'0 p'q'
  have Dr := disp_sq u q'0 qq
  rw [← hdl, ← hel] at Dl
  rw [← hdm] at Dm
  rw [← hdr, ← her] at Dr
  have ll : 0 ≤ p' - p := sub_nonneg.mpr pp
  have lr : 0 ≤ q - q' := sub_nonneg.mpr qq
  have em : energy u q' - energy u p' ≤ E := by
    have h1 := energy_mono u q'0 (hit k)
    have h2 := energy_mono u le_rfl p'0
    rw [energy_zero] at h2
    linarith
  have Dm' : dm ^ 2 ≤ 2 * E * (3 * ρ k) := by
    refine le_trans Dm ?_
    exact mul_le_mul (by linarith) inner (sub_nonneg.mpr p'q') (by linarith)
  have cross : dl * dr ≤ el * (q - q') + er * (p' - p) := by
    have s : (dl * dr) ^ 2 ≤ (el * (q - q') + er * (p' - p)) ^ 2 := by
      have m := mul_le_mul Dl Dr (sq_nonneg dr)
        (mul_nonneg (mul_nonneg zero_le_two el0) ll)
      nlinarith only [m, sq_nonneg (el * (q - q') - er * (p' - p))]
    have nn : 0 ≤ el * (q - q') + er * (p' - p) :=
      add_nonneg (mul_nonneg el0 lr) (mul_nonneg er0 ll)
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq s nn)
  have outer : (dl + dr) ^ 2 ≤ 2 * (E / N) * (q - p) := by
    have sum : el + er ≤ E / N := by
      have : g (k + 1) - g k = el + er := by
        simp only [hg, hel, her, ← hp, ← hq, ← hp', ← hq']; ring
      linarith
    have a1 : (dl + dr) ^ 2 ≤ 2 * (el + er) * ((p' - p) + (q - q')) := by
      nlinarith only [Dl, Dr, cross]
    refine le_trans a1 ?_
    refine mul_le_mul (by linarith) (by linarith) (add_nonneg ll lr) ?_
    exact mul_nonneg zero_le_two (div_nonneg hE Npos.le)
  have total : u.pos q - u.pos p = dm + (dl + dr) := by simp only [hdl, hdm, hdr]; ring
  have len : 0 < q - p := sub_pos.mpr pq
  rw [div_le_iff₀ (by positivity), total]
  have Mk : 96 * E * ρ k ≤ κ * (q - p) := by
    have h1 : κ * (M * ρ k) ≤ κ * (q - p) :=
      mul_le_mul_of_nonneg_left (next ▸ long) hκ.le
    have e : κ * (M * ρ k) = 96 * E * ρ k + κ * ρ k := by rw [hM]; field_simp
    have : 0 ≤ κ * ρ k := mul_nonneg hκ.le (ρpos k).le
    linarith
  have NE : 32 * (E / N) ≤ κ := by
    have h1 : 32 * E / κ ≤ N := by
      have := Nat.le_ceil (32 * E / κ)
      have c : ((⌈32 * E / κ⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.le_succ _
      linarith
    rw [div_le_iff₀ hκ] at h1
    rw [← mul_div_assoc, div_le_iff₀ Npos]
    linarith
  have NEl := mul_le_mul_of_nonneg_right NE len.le
  nlinarith only [sq_nonneg (dm - (dl + dr)), Dm', outer, Mk, NEl]

/-- Replace a path by the chord on `(p, q]`. -/
def chord (u : Path) (p q : ℝ) : Path where
  pos s := u.pos 0 + ∫ v in (0 : ℝ)..s,
    (Ioc p q).piecewise (fun _ => (u.pos q - u.pos p) / (q - p)) u.velocity v
  velocity := (Ioc p q).piecewise (fun _ => (u.pos q - u.pos p) / (q - p)) u.velocity
  locallySquareIntegrable s hs :=
    MemLp.piecewise measurableSet_Ioc (memLp_const _)
      ((u.locallySquareIntegrable s hs).restrict _)
  primitive s _ := by simp

lemma chord_velocity_in (u : Path) {p q v : ℝ} (hv : v ∈ Ioc p q) :
    (chord u p q).velocity v = (u.pos q - u.pos p) / (q - p) := by
  simp only [chord, Set.piecewise, if_pos hv]

lemma chord_velocity_out (u : Path) {p q v : ℝ} (hv : v ∉ Ioc p q) :
    (chord u p q).velocity v = u.velocity v := by
  simp only [chord, Set.piecewise, if_neg hv]

lemma chord_start (u : Path) (p q : ℝ) : (chord u p q).pos 0 = u.pos 0 := by simp [chord]

/-- The chord path agrees with the original outside the replaced stretch. -/
lemma chord_pos (u : Path) {p q s : ℝ} (p0 : 0 ≤ p) (pq : p < q) (hs : 0 ≤ s)
    (out : s ≤ p ∨ q ≤ s) : (chord u p q).pos s = u.pos s := by
  have left : ∀ x : ℝ, 0 ≤ x → x ≤ p → (chord u p q).pos x = u.pos x := by
    intro x x0 xp
    rw [(chord u p q).primitive x x0, u.primitive x x0, chord_start]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le x0] at hv
    exact chord_velocity_out u fun h => absurd h.1 (not_lt.mpr (le_trans hv.2 xp))
  rcases out with h | h
  · exact left s hs h
  have q0 : 0 ≤ q := le_trans p0 pq.le
  have atq : (chord u p q).pos q = u.pos q := by
    have d := pos_sub (chord u p q) p0 q0
    have c : (∫ v in p..q, (chord u p q).velocity v)
        = ∫ _ in p..q, (u.pos q - u.pos p) / (q - p) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
      rw [uIoc_of_le pq.le] at hv
      exact chord_velocity_in u hv
    rw [c, intervalIntegral.integral_const, smul_eq_mul, left p p0 le_rfl] at d
    have e : (q - p) * ((u.pos q - u.pos p) / (q - p)) = u.pos q - u.pos p := by
      have : q - p ≠ 0 := (sub_pos.mpr pq).ne'
      field_simp
    linarith
  have d1 := pos_sub (chord u p q) q0 hs
  have d2 := pos_sub u q0 hs
  have c : (∫ v in q..s, (chord u p q).velocity v) = ∫ v in q..s, u.velocity v := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le h] at hv
    exact chord_velocity_out u fun m => absurd hv.1 (not_lt.mpr m.2)
  linarith

/-- Outside the replaced stretch neither the cost nor the energy changes. -/
lemma chord_outside {r : Growth} {t : ℝ} (u : Path) {p q a b : ℝ} (p0 : 0 ≤ p) (pq : p < q)
    (a0 : 0 ≤ a) (ab : a ≤ b) (out : b ≤ p ∨ q ≤ a) :
    (∫ s in a..b, integrand r t (chord u p q) s) = (∫ s in a..b, integrand r t u s) ∧
      energy (chord u p q) b - energy (chord u p q) a = energy u b - energy u a := by
  have b0 : 0 ≤ b := le_trans a0 ab
  have same : ∀ᵐ v : ℝ, v ∈ uIoc a b →
      (chord u p q).velocity v = u.velocity v ∧ (chord u p q).pos v = u.pos v := by
    filter_upwards [Measure.ae_ne volume p] with v hvp hv
    rw [uIoc_of_le ab] at hv
    have v0 : 0 ≤ v := le_trans a0 hv.1.le
    rcases out with h | h
    · have vp : v ≤ p := le_trans hv.2 h
      exact ⟨chord_velocity_out u fun m => absurd m.1 (not_lt.mpr vp),
        chord_pos u p0 pq v0 (Or.inl vp)⟩
    · have qv : q < v := lt_of_le_of_lt h hv.1
      exact ⟨chord_velocity_out u fun m => absurd m.2 (not_le.mpr qv),
        chord_pos u p0 pq v0 (Or.inr qv.le)⟩
  constructor
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [same] with v hv hm
    unfold integrand
    rw [(hv hm).1, (hv hm).2]
  · rw [energy_sub _ a0 b0, energy_sub _ a0 b0]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [same] with v hv hm
    rw [(hv hm).1]

/-- The concentration lemma. -/
theorem concentration {r : Growth} {t κ R E : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hr : Measurable (Function.uncurry r))
    (hbound : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, 0 ≤ r s y ∧ r s y ≤ R) :
    ∃ ℓ > 0, ∀ f : Path, energy f t ≤ E → ∀ e s0 c : ℝ, 0 ≤ s0 → e < κ / 4 → e < s0 * ℓ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
        cost r t f b - cost r t f a ≤ κ + e - s0 * (b - a)) →
      (∀ s ∈ Icc (0 : ℝ) t, cost r t f s ≤ c) →
      ∃ u : Path, u.pos 0 = f.pos 0 ∧ u.pos t = f.pos t ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → cost r t u b - cost r t u a < κ) ∧
        ∀ s ∈ Icc (0 : ℝ) t, cost r t u s ≤ c := by
  obtain ⟨ℓ, ℓ0, window⟩ := good_window ht hκ hR hE
  refine ⟨ℓ, ℓ0, fun f fE e s0 c s00 eκ es weak final => ?_⟩
  have hB : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, |r s y| ≤ R := by
    intro s hs y
    obtain ⟨h1, h2⟩ := hbound s hs y
    rw [abs_le]; constructor <;> linarith
  have hi : ∀ z : Path, IntervalIntegrable (integrand r t z) volume 0 t :=
    integrand_integrable hr hB ht.le
  have sub : ∀ (z : Path) (a b : ℝ), 0 ≤ a → a ≤ t → 0 ≤ b → b ≤ t →
      IntervalIntegrable (integrand r t z) volume a b := by
    intro z a b a0 at' b0 bt
    refine (hi z).mono_set ?_
    rw [uIcc_of_le ht.le]
    exact uIcc_subset_Icc ⟨a0, at'⟩ ⟨b0, bt⟩
  have costsub : ∀ (z : Path) (a b : ℝ), 0 ≤ a → a ≤ t → 0 ≤ b → b ≤ t →
      cost r t z b - cost r t z a = ∫ s in a..b, integrand r t z s := by
    intro z a b a0 at' b0 bt
    exact intervalIntegral.integral_interval_sub_left (sub z 0 b le_rfl ht.le b0 bt)
      (sub z 0 a le_rfl ht.le a0 at')
  set Inv : Path → Prop := fun u => ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
    (cost r t u b - cost r t u a = cost r t f b - cost r t f a ∧
      energy u b - energy u a = energy f b - energy f a) ∨
    ∃ a' b' : ℝ, 0 ≤ a' ∧ a' ≤ a ∧ b ≤ b' ∧ b' ≤ t ∧
      cost r t u b - cost r t u a ≤ cost r t f b' - cost r t f a' - κ / 4 with hInv
  have loop : ∀ (n : ℕ) (u : Path), u.pos 0 = f.pos 0 → u.pos t = f.pos t → Inv u →
      energy u t ≤ E → energy u t < n * (κ / 4) →
      ∃ w : Path, w.pos 0 = f.pos 0 ∧ w.pos t = f.pos t ∧ Inv w ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a < ℓ → energy w b - energy w a ≤ κ / 2 := by
    intro n
    induction n with
    | zero =>
        intro u _ _ _ _ small
        have := energy_mono u le_rfl ht.le
        rw [energy_zero] at this
        rw [Nat.cast_zero, zero_mul] at small
        linarith
    | succ n ih =>
        intro u u0 ut inv uE small
        by_cases good : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a < ℓ →
            energy u b - energy u a ≤ κ / 2
        · exact ⟨u, u0, ut, inv, good⟩
        push Not at good
        obtain ⟨a, b, a0, ab, bt, short, bad⟩ := good
        obtain ⟨p, q, p0, pa, bq, qt, pq, Rpq, line⟩ := window u uE a b a0 ab bt short
        set w := chord u p q with hw
        have q0 : 0 ≤ q := le_trans p0 pq.le
        have pt : p ≤ t := le_trans pq.le qt
        set m := (u.pos q - u.pos p) / (q - p) with hm
        have mline : m ^ 2 / 2 * (q - p) ≤ κ / 8 := by
          have e1 : m ^ 2 / 2 * (q - p) = (u.pos q - u.pos p) ^ 2 / (2 * (q - p)) := by
            have : q - p ≠ 0 := (sub_pos.mpr pq).ne'
            rw [hm]; field_simp
          rw [e1]; exact line
        have heavy : κ / 2 ≤ energy u q - energy u p := by
          have h1 := energy_mono u p0 pa
          have h2 := energy_mono u (le_trans a0 ab) bq
          linarith
        -- energy of the new path on the replaced stretch
        have wE : energy w q - energy w p = m ^ 2 / 2 * (q - p) := by
          rw [energy_sub w p0 q0]
          have c' : (∫ v in p..q, (w.velocity v) ^ 2 / 2) = ∫ _ in p..q, m ^ 2 / 2 := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
            rw [uIoc_of_le pq.le] at hv
            rw [hw, chord_velocity_in u hv]
          rw [c', intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        -- cost of the old path on the replaced stretch
        have gain : energy u q - energy u p - R * (q - p)
            ≤ cost r t u q - cost r t u p := by
          rw [costsub u p q p0 pt q0 qt, energy_sub u p0 q0]
          have c' : (∫ v in p..q, ((u.velocity v) ^ 2 / 2 - R))
              = (∫ v in p..q, (u.velocity v) ^ 2 / 2) - R * (q - p) := by
            rw [intervalIntegral.integral_sub (sq_integrable u p0 q0)
              intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm R]
          rw [← c']
          refine intervalIntegral.integral_mono_on pq.le
            ((sq_integrable u p0 q0).sub intervalIntegrable_const)
            (sub u p q p0 pt q0 qt) fun v hv => ?_
          have := (hbound (t - v) (by linarith [hv.2]) (u.pos v)).2
          unfold integrand; linarith
        -- cost of the new path inside the replaced stretch
        have inside : ∀ x y : ℝ, p ≤ x → x ≤ y → y ≤ q →
            cost r t w y - cost r t w x ≤ κ / 8 := by
          intro x y px xy yq
          have x0 : 0 ≤ x := le_trans p0 px
          have y0 : 0 ≤ y := le_trans x0 xy
          have yt : y ≤ t := le_trans yq qt
          have xt : x ≤ t := le_trans xy yt
          rw [costsub w x y x0 xt y0 yt]
          have le : (∫ v in x..y, integrand r t w v) ≤ ∫ _ in x..y, m ^ 2 / 2 := by
            refine intervalIntegral.integral_mono_ae_restrict xy (sub w x y x0 xt y0 yt)
              intervalIntegrable_const ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae (Measure.ae_ne volume p)] with v hv hvp
            have pv : p < v := lt_of_le_of_ne (le_trans px hv.1) (Ne.symm hvp)
            have vq : v ≤ q := le_trans hv.2 yq
            have rn := (hbound (t - v) (by linarith) (w.pos v)).1
            unfold integrand
            rw [show w.velocity v = m from chord_velocity_in u ⟨pv, vq⟩]
            linarith
          refine le_trans le ?_
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          refine le_trans ?_ mline
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have outside : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → y ≤ p ∨ q ≤ x →
            cost r t w y - cost r t w x = cost r t u y - cost r t u x ∧
              energy w y - energy w x = energy u y - energy u x := by
          intro x y x0 xy yt out
          have y0 : 0 ≤ y := le_trans x0 xy
          have xt : x ≤ t := le_trans xy yt
          obtain ⟨c1, c2⟩ := chord_outside (r := r) (t := t) u p0 pq x0 xy out
          refine ⟨?_, c2⟩
          rw [costsub w x y x0 xt y0 yt, costsub u x y x0 xt y0 yt]
          exact c1
        have inv' : Inv w := by
          intro x y x0 xy yt
          by_cases out : y ≤ p ∨ q ≤ x
          · obtain ⟨c1, c2⟩ := outside x y x0 xy yt out
            rw [c1, c2]
            exact inv x y x0 xy yt
          push Not at out
          obtain ⟨py, xq⟩ := out
          right
          have y0 : 0 ≤ y := le_trans x0 xy
          set x1 := max x p with hx1
          set y1 := min y q with hy1
          have x1y1 : x1 ≤ y1 := max_le (le_min xy xq.le) (le_min py.le pq.le)
          have mid := inside x1 y1 (le_max_right _ _) x1y1 (min_le_right _ _)
          have head : cost r t w x1 - cost r t w x
              = cost r t u p - cost r t u (min x p) := by
            rcases le_total x p with h | h
            · rw [hx1, max_eq_right h, min_eq_left h]
              exact (outside x p x0 h pt (Or.inl le_rfl)).1
            · rw [hx1, max_eq_left h, min_eq_right h, sub_self, sub_self]
          have tail : cost r t w y - cost r t w y1
              = cost r t u (max y q) - cost r t u q := by
            rcases le_total q y with h | h
            · rw [hy1, min_eq_right h, max_eq_left h]
              exact (outside q y q0 h yt (Or.inr le_rfl)).1
            · rw [hy1, min_eq_left h, max_eq_right h, sub_self, sub_self]
          have A0 : 0 ≤ min x p := le_min x0 p0
          have AB : min x p ≤ max y q :=
            le_trans (min_le_left _ _) (le_trans xy (le_max_left _ _))
          have Bt : max y q ≤ t := max_le yt qt
          have step : cost r t w y - cost r t w x
              ≤ cost r t u (max y q) - cost r t u (min x p) - κ / 4 := by
            linarith
          rcases inv (min x p) (max y q) A0 AB Bt with ⟨c1, _⟩ | ⟨a', b', h1, h2, h3, h4, h5⟩
          · exact ⟨min x p, max y q, A0, min_le_left _ _, le_max_left _ _, Bt, c1 ▸ step⟩
          · exact ⟨a', b', h1, le_trans h2 (min_le_left _ _),
              le_trans (le_max_left _ _) h3, h4, by linarith⟩
        have drop : energy w t ≤ energy u t - κ / 4 := by
          have h1 := (outside 0 p le_rfl p0 pt (Or.inl le_rfl)).2
          have h2 := (outside q t q0 qt le_rfl (Or.inr le_rfl)).2
          simp only [energy_zero, sub_zero] at h1
          have Rnn : 0 ≤ R * (q - p) := mul_nonneg hR (sub_nonneg.mpr pq.le)
          linarith
        refine ih w ?_ ?_ inv' (le_trans drop (by linarith)) ?_
        · rw [hw, chord_start, u0]
        · rw [hw, chord_pos u p0 pq ht.le (Or.inr qt), ut]
        · push_cast at small
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (energy f t / (κ / 4))
  have start : energy f t < n * (κ / 4) := (div_lt_iff₀ (by positivity)).mp hn
  obtain ⟨w, w0, wt, inv, calm⟩ := loop n f rfl rfl
    (fun a b _ _ _ => Or.inl ⟨rfl, rfl⟩) fE start
  refine ⟨w, w0, wt, fun a b a0 ab bt => ?_, fun s hs => ?_⟩
  · have b0 : 0 ≤ b := le_trans a0 ab
    rcases inv a b a0 ab bt with ⟨c1, c2⟩ | ⟨a', b', h1, h2, h3, h4, h5⟩
    · by_cases short : b - a < ℓ
      · have en := calm a b a0 ab bt short
        have le : cost r t w b - cost r t w a ≤ energy w b - energy w a := by
          rw [costsub w a b a0 (le_trans ab bt) b0 bt, energy_sub w a0 b0]
          refine intervalIntegral.integral_mono_on ab
            (sub w a b a0 (le_trans ab bt) b0 bt) (sq_integrable w a0 b0) fun v hv => ?_
          have := (hbound (t - v) (by linarith [hv.2]) (w.pos v)).1
          unfold integrand; linarith
        linarith
      · have w' := weak a b a0 ab bt
        have := mul_le_mul_of_nonneg_left (not_lt.mp short) s00
        rw [c1]; linarith
    · have w' := weak a' b' h1 (le_trans h2 (le_trans ab h3)) h4
      have : 0 ≤ s0 * (b' - a') := mul_nonneg s00 (by linarith)
      linarith
  · have zero : ∀ z : Path, cost r t z 0 = 0 := fun z => by simp [cost]
    rcases inv 0 s le_rfl hs.1 hs.2 with ⟨c1, _⟩ | ⟨a', b', h1, h2, h3, h4, h5⟩
    · rw [zero, zero, sub_zero, sub_zero] at c1
      rw [c1]; exact final s hs
    · have a'0 : a' = 0 := le_antisymm h2 h1
      rw [a'0, zero, zero, sub_zero, sub_zero] at h5
      have := final b' ⟨le_trans hs.1 h3, h4⟩
      linarith

end

end Lip2105

import CriticalScaling.Band.Blocks
import CriticalScaling.Continuous.UpperBase

/-! The exponential cell bound for a 2/1 band, in the form used by the
upper bound with charged cells. -/

namespace Lip2105

open MeasureTheory ProbabilityTheory Set Filter OMA.S_arxiv_2105_06985
open scoped ENNReal Topology

noncomputable section

private lemma exp_product (F : Finset ℕ) (w : ℕ → ℝ) :
    (∏ i ∈ F, ENNReal.ofReal (Real.exp (w i))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ F, w i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma log_baseline {d b : ℝ} (hd : 0 < d) (hb : 1 ≤ b) :
    let z := d / 64
    Real.log (1 + d * (b + 3 * z)) ≤ d * (Real.log (1 + d * b) / d + 3 * z) := by
  dsimp only
  have bd : 0 ≤ d * b := mul_nonneg hd.le (zero_le_one.trans hb)
  have zd : 0 ≤ d * (3 * (d / 64)) := by positivity
  have bpos : 0 < 1 + d * b := by linarith
  have zpos : 0 < 1 + d * (3 * (d / 64)) := by linarith
  have pos : 0 < 1 + d * (b + 3 * (d / 64)) := by nlinarith only [bd, zd]
  have le : 1 + d * (b + 3 * (d / 64)) ≤ (1 + d * b) * (1 + d * (3 * (d / 64))) := by
    nlinarith only [mul_nonneg bd zd]
  have cmp := Real.log_le_log pos le
  rw [Real.log_mul bpos.ne' zpos.ne'] at cmp
  have zlog := Real.log_le_sub_one_of_pos zpos
  have eq : d * (Real.log (1 + d * b) / d + 3 * (d / 64)) =
      Real.log (1 + d * b) + d * (3 * (d / 64)) := by field_simp
  rw [eq]
  linarith only [cmp, zlog]

private lemma upper_baseline_exp {d b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 3) (hb : 1 ≤ b)
    (hb2 : b ≤ 2) :
    let z := d / 64
    let g := Real.log (1 + d * b) / d + 3 * z
    0 ≤ g ∧ g ≤ 3 := by
  dsimp only
  have b0 : 0 ≤ b := zero_le_one.trans hb
  have pos : 0 < 1 + d * b := by positivity
  have hln : 0 ≤ Real.log (1 + d * b) := Real.log_nonneg (by linarith only [mul_nonneg hd.le b0])
  have hle : Real.log (1 + d * b) / d ≤ b := by
    apply (div_le_iff₀ hd).mpr
    linarith only [Real.log_le_sub_one_of_pos pos, show b * d = d * b by ring]
  exact ⟨by positivity, by linarith only [hle, hb2, hd1]⟩

private lemma cantor_block_count {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (n : ℕ) :
    let N := ⌈1 / d⌉₊
    let k := (n - 1) / N + 1
    1 ≤ N ∧ (N : ℝ) * d ≤ 2 ∧ n - 1 ≤ k * N ∧ (k : ℝ) ≤ (n : ℝ) * d + 1 := by
  dsimp only
  set N := ⌈1 / d⌉₊
  set k := (n - 1) / N + 1
  have N1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
  have N0 : 0 < (N : ℝ) := by exact_mod_cast N1
  have g := Nat.le_ceil (1 / d)
  have g' := Nat.ceil_lt_add_one (show 0 ≤ 1 / d by positivity)
  have low : 1 ≤ (N : ℝ) * d := (div_le_iff₀ d0).mp g
  have top : (N : ℝ) * d ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right g'.le d0.le
    rw [add_mul, div_mul_cancel₀ _ d0.ne', one_mul] at h
    linarith only [h, d1]
  have cover : n - 1 ≤ k * N := by
    have Npos : 0 < N := N1
    have h1 := Nat.mod_lt (n - 1) Npos
    have h2 := Nat.div_add_mod (n - 1) N
    rw [Nat.mul_comm N ((n - 1) / N)] at h2
    dsimp [k]
    rw [Nat.add_mul, one_mul]
    omega
  have kbound : (k : ℝ) ≤ (n : ℝ) * d + 1 := by
    dsimp [k]
    push_cast
    have h1 : (((n - 1) / N : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / N := Nat.cast_div_le
    have h2 : (((n - 1 : ℕ) : ℝ) / N) ≤ (n : ℝ) * d := by
      apply (div_le_iff₀ N0).mpr
      have a : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have b := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith only [a, b]
    linarith only [h1, h2]
  exact ⟨N1, top, cover, kbound⟩

open Classical in
set_option maxHeartbeats 0 in
theorem cantor_sampled_cell_bound {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {σ a d h lam : ℝ} (hσ : 0 < σ) (ha : 0 < a) (ha1 : a ≤ 1)
    (d0 : 0 < d) (d1 : d ≤ 1 / 3) (h0 : 0 < h) (hhd : h ≤ d)
    (hlam : 0 < lam) (hlamd : lam * d < 1) (hlamz : lam * Real.log 2 ≤ 1 / 64)
    (hv0 : ENNReal.ofReal (Real.exp (1 / lam) - 1) *
      ENNReal.ofReal (4 * Real.exp 2 * (2 * a + h / d)) ≤ (2 : ℝ≥0∞)⁻¹)
    (Q : Growth) (hQ : ∀ s y, truncatedBandRate f σ s y ≤ Q s y)
    (τ : ℝ) (τ0 : 0 < τ) (Dm : ℝ) (Dm0 : 0 < Dm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ j : ℕ, ∀ (l : ℤ) (J : Finset ℤ) (D w b : ℝ), 0 ≤ D → D ≤ Dm → 0 < w → w ≤ Dm →
      1 ≤ b → b ≤ 2 →
      let k0 : ℕ := ⌊(j : ℝ) * τ / (ε * d)⌋₊
      let k1 : ℕ := ⌊((j + 1 : ℕ) : ℝ) * τ / (ε * d)⌋₊
      let n := k1 - k0
      let z := d / 64
      let α := (1 - lam * d) * (d / wide d h)
      (∀ k < n, ∀ i : ℤ, ¬ w / ε ≤ |h * ((i - l : ℤ) : ℝ)| →
        Q (ε * ((k0 + k : ℕ) : ℝ) * d) (ε * i * h) ≤ b + 3 * z) →
      (∀ j ∈ J, D / ε ≤ |h * ((j - l : ℤ) : ℝ)|) →
      (∑ i ∈ J, lin d h (fun k i => meanAt (fixedBandRate f) ε d h (k0 + k) i) (delta l) n i) ≤
        ENNReal.ofReal ((2 + 2 * n) * Real.exp
          (-(min (α * D ^ 2 / (2 * τ) - τ * (Real.log (1 + d * b) / d + 4 * z) -
              cantorCharge f σ a (j * τ) ((j + 1) * τ))
                 (α * w ^ 2 / (2 * τ) - τ * 3) / ε) + C)) := by
  let G := Dm ^ 2 * d / (2 * τ ^ 2)
  let Ct := d * (1 + 1 / a)
  let Co := d + lam * d * (d + 1) * Real.log 2
  let C := 3 * d + G + Ct + Co
  have G0 : 0 ≤ G := by dsimp [G]; positivity
  have Ct0 : 0 ≤ Ct := by dsimp [Ct]; positivity
  have Co0 : 0 ≤ Co := by dsimp [Co]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [ev_le (div_pos τ0 d0), ev_le (div_pos hσ (mul_pos ha d0))] with ε hετ hεσ
  have ε0 := hετ.1
  have εd := mul_pos ε0 d0
  have ετ : ε * d ≤ τ := (le_div_iff₀ d0).mp hετ.2
  have εσ : a * (ε * d) ≤ σ := by
    have h := (le_div_iff₀ (mul_pos ha d0)).mp hεσ.2
    nlinarith only [h]
  intro j l J D w b D0 DD w0 wD b1 b2
  dsimp only
  set k0 := ⌊(j : ℝ) * τ / (ε * d)⌋₊
  set k1 := ⌊((j + 1 : ℕ) : ℝ) * τ / (ε * d)⌋₊
  set n := k1 - k0
  set z := d / 64
  set α := (1 - lam * d) * (d / wide d h)
  intro near far
  obtain ⟨n1, nup, times⟩ := cantor_mesh_block_times ε0 d0 τ0 ετ j
  change 1 ≤ n at n1
  change (n : ℝ) ≤ τ / (ε * d) + 1 at nup
  let m := fun k i => meanAt (fixedBandRate f) ε d h (k0 + k) i
  let v := ENNReal.ofReal (Real.exp (1 / lam) - 1)
  have logv : 1 + v = ENNReal.ofReal (Real.exp (1 / lam)) := by
    have hv : 0 ≤ Real.exp (1 / lam) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hv]
    congr 1
    ring
  let N := ⌈1 / d⌉₊
  let k := (n - 1) / N + 1
  have d1' : d ≤ 1 := by linarith
  obtain ⟨_, Nh, NK, kB⟩ := cantor_block_count d0 d1' n
  change (N : ℝ) * d ≤ 2 at Nh
  change n - 1 ≤ k * N at NK
  change (k : ℝ) ≤ (n : ℝ) * d + 1 at kB
  let p := 1 / (1 - lam * d)
  let q := 1 / (lam * d)
  have pinv : 1 / p = 1 - lam * d := by simp [p]
  have qinv : 1 / q = lam * d := by simp [q]
  have hpq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨?_, ?_⟩
    · dsimp [p]
      apply (lt_div_iff₀ (sub_pos.mpr hlamd)).mpr
      linarith only [mul_pos hlam d0]
    · simpa only [one_div] using (show 1 / p + 1 / q = 1 by rw [pinv, qinv]; ring)
  let S₀ := centeredBandSites d h a
  let u (i : ℤ) := ENNReal.ofReal (Real.exp (d * (if i ∈ S₀ then 1 else 0)))
  have hu (i : ℤ) : u i ^ q = 1 + if i ∈ S₀ then v else 0 := by
    by_cases hi : i ∈ S₀
    · simp only [u, if_pos hi, mul_one, exp_ofReal_rpow, logv]
      congr 1
      congr 1
      dsimp [q]
      field_simp
    · simp [u, hi, ENNReal.one_rpow]
  let flag (s : ℕ) := exceptionalGeneration f σ a (ε * d) (k0 + s)
  let B₀ := 1 + d * (b + 3 * z)
  have Bpos : 0 < B₀ := by dsimp [B₀, z]; positivity
  let btime (s : ℕ) := ENNReal.ofReal (B₀ * Real.exp (d * (if flag s then 1 else 0)))
  let Cap := ENNReal.ofReal (Real.exp (d * 3))
  have inside (s : ℕ) (hs : s < n) (i : ℤ)
      (tube : ¬ w / ε ≤ |h * ((i - l : ℤ) : ℝ)|) : m s i ≤ btime s * u i := by
    let tm := ε * ((k0 + s : ℕ) : ℝ) * d
    let y := ε * (i : ℝ) * h
    have eqt : tm = ((k0 + s : ℕ) : ℝ) * (ε * d) := by dsimp [tm]; ring
    have hit : (a * (ε * d) < f tm ∧ f tm < 2 * σ) ↔ flag s := by rw [eqt]; rfl
    have thin : |y| ≤ a * (ε * d) ↔ i ∈ S₀ := by
      rw [show S₀ = centeredBandSites d h a from rfl, mem_centeredBandSites h0,
        show y = ε * (h * i) by dsimp [y]; ring, abs_mul, abs_of_pos ε0,
        show a * (ε * d) = ε * (a * d) by ring]
      exact mul_le_mul_iff_of_pos_left ε0
    have key := fixed_band_le_trunc_add_charges f hσ (a := a) (b := ε * d) tm y
    rw [if_congr hit rfl rfl, if_congr thin rfl rfl] at key
    have upper := (hQ tm y).trans (near s hs i tube)
    have cmp : fixedBandRate f tm y ≤ b + 3 * z + (if flag s then 1 else 0) +
        (if i ∈ S₀ then 1 else 0) := by linarith only [key, upper]
    simp only [btime, u]
    rw [← ENNReal.ofReal_mul (mul_nonneg Bpos.le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have product := one_add_growth_le_product d0.le
      (show 0 ≤ b + 3 * z by dsimp [z]; positivity)
      (show 0 ≤ (if flag s then (1 : ℝ) else 0) by split <;> norm_num)
      (show 0 ≤ (if i ∈ S₀ then (1 : ℝ) else 0) by split <;> norm_num)
      cmp
    change 1 + fixedBandRate f tm y * d ≤ _
    rw [mul_comm (fixedBandRate f tm y) d]
    exact product
  have all (s : ℕ) (i : ℤ) : m s i ≤ Cap := by
    have bound : fixedBandRate f (ε * ((k0 + s : ℕ) : ℝ) * d) (ε * i * h) ≤ 2 := by
      unfold fixedBandRate
      split <;> norm_num
    apply ENNReal.ofReal_le_ofReal
    have le := mul_le_mul_of_nonneg_right bound d0.le
    linarith only [le, Real.add_one_le_exp (d * 3), d0]
  obtain ⟨M, Mn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change n = M + 1 at Mn
  have hMN : M ≤ k * N := by simpa only [Mn, Nat.add_sub_cancel] using NK
  have kernel := cantor_weighted_block_cell d0 d1' h0 hhd ha.le Nh v hv0 hpq m u btime hu
    k M hMN l (w := w / ε) Cap J
    (by rw [← Mn]; exact inside) (fun s _ i => all s i)
  rw [← Mn] at kernel
  have tailD : (∑ i ∈ J, conv d h n (i - l)) ≤ tail d h n (D / ε) := by
    have eq (i : ℤ) (hi : i ∈ J) : conv d h n (i - l) =
        (fun k : ℤ => if D / ε ≤ |h * (k : ℝ)| then conv d h n k else 0) (i - l) := by
      simp only [if_pos (far i hi)]
    rw [Finset.sum_congr rfl eq]
    unfold tail
    rw [← tsum_shift (fun k : ℤ => if D / ε ≤ |h * (k : ℝ)| then conv d h n k else 0) l]
    exact ENNReal.sum_le_tsum _

  let g := Real.log (1 + d * b) / d + 3 * z
  have gb := upper_baseline_exp d0 d1 b1 b2
  have g0 : 0 ≤ g := gb.1
  have g3 : g ≤ 3 := gb.2
  have count := block_exception_count hf ε0 d0 ha ha1 εσ k0 n times
  have sumFlag : (∑ s ∈ Finset.range n, d * (if flag s then (1 : ℝ) else 0)) =
      ((Finset.range n).filter flag).card * d := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have prod_le : (∏ s ∈ Finset.range n, btime s) ≤
      ENNReal.ofReal (Real.exp (τ * g / ε + cantorCharge f σ a (j * τ) ((j + 1) * τ) / ε
        + 3 * d + Ct)) := by
    simp only [btime, ENNReal.ofReal_mul Bpos.le, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, exp_product, sumFlag]
    rw [← ENNReal.ofReal_pow Bpos.le, ← ENNReal.ofReal_mul (pow_nonneg Bpos.le _),
      ← Real.exp_log (pow_pos Bpos _), ← Real.exp_add, Real.log_pow]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    have base : (n : ℝ) * Real.log B₀ ≤ τ * g / ε + 3 * d := by
      have lg : Real.log B₀ ≤ d * g := log_baseline d0 b1
      have le := (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans
        (mul_le_mul_of_nonneg_right nup (mul_nonneg d0.le g0))
      have e : (τ / (ε * d) + 1) * (d * g) = τ * g / ε + d * g := by field_simp
      rw [e] at le
      linarith only [le, mul_le_mul_of_nonneg_left g3 d0.le]
    change ((Finset.range n).filter flag).card * d ≤
      cantorCharge f σ a (j * τ) ((j + 1) * τ) / ε + Ct at count
    linarith only [base, count]
  have occ_le : ((1 + v) * (2 : ℝ≥0∞) ^ k) ^ (1 / q) ≤
      ENNReal.ofReal (Real.exp (τ * z / ε + Co)) := by
    rw [logv, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) k), Real.log_pow,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, exp_ofReal_rpow, qinv]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have lnn : 0 ≤ lam * d * Real.log 2 := by positivity
    have kk := mul_le_mul_of_nonneg_right kB lnn
    have nn := mul_le_mul_of_nonneg_right nup (mul_nonneg d0.le lnn)
    have eq : (τ / (ε * d) + 1) * (d * (lam * d * Real.log 2)) =
        τ * (lam * d * Real.log 2) / ε + d * (lam * d * Real.log 2) := by field_simp
    rw [eq] at nn
    have zle : lam * d * Real.log 2 ≤ z := by
      have := mul_le_mul_of_nonneg_right hlamz d0.le
      dsimp [z]
      nlinarith only [this]
    have rate := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zle τ0.le) ε0.le
    have v₀ : (1 / lam) * (lam * d) = d := by field_simp
    calc
      _ = d + (k : ℝ) * (lam * d * Real.log 2) := by rw [add_mul, v₀]; ring
      _ ≤ d + ((n : ℝ) * d + 1) * (lam * d * Real.log 2) := add_le_add_right kk _
      _ = d + ((n : ℝ) * (d * (lam * d * Real.log 2)) + lam * d * Real.log 2) := by ring
      _ ≤ d + (τ * (lam * d * Real.log 2) / ε + d * (lam * d * Real.log 2) +
          lam * d * Real.log 2) := add_le_add_right (add_le_add_left nn _) _
      _ = τ * (lam * d * Real.log 2) / ε + Co := by dsimp [Co]; ring
      _ ≤ _ := add_le_add_left rate _
  have αpos : 0 < α := by dsimp [α]; exact mul_pos (sub_pos.mpr hlamd) (by unfold wide; positivity)
  have αle : α ≤ d / wide d h :=
    mul_le_of_le_one_left (by unfold wide; positivity) (by nlinarith only [mul_nonneg hlam.le d0.le])
  have gaussD := cantor_block_gaussian ε0 d0 h0 τ0 n1 nup D0 DD
  have tpow : (∑ i ∈ J, conv d h n (i - l)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * Real.exp (-(α * D ^ 2 / (2 * τ) / ε) + G)) := by
    refine (ENNReal.rpow_le_rpow (tailD.trans gaussD) (one_div_nonneg.mpr hpq.pos.le)).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpq.pos.le), exp_ofReal_rpow,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), pinv]
    apply mul_le_mul'
    · simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_one] using
        (ENNReal.rpow_le_rpow_of_exponent_le (show 1 ≤ (2 : ℝ≥0∞) by norm_num)
          (show 1 - lam * d ≤ 1 by linarith only [mul_nonneg hlam.le d0.le]))
    · apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      have he : (d / wide d h * D ^ 2 / (2 * τ) / ε) * (1 - lam * d) =
          α * D ^ 2 / (2 * τ) / ε := by dsimp [α]; ring
      change (-(d / wide d h * D ^ 2 / (2 * τ) / ε) + G) * (1 - lam * d) ≤ _
      rw [add_mul, neg_mul, he]
      linarith only [mul_nonneg G0 (mul_nonneg hlam.le d0.le)]
  let L := α * D ^ 2 / (2 * τ) -
    τ * (Real.log (1 + d * b) / d + 4 * z) - cantorCharge f σ a (j * τ) ((j + 1) * τ)
  let Λ := α * w ^ 2 / (2 * τ) - τ * 3
  have good : (∏ s ∈ Finset.range n, btime s) *
        (∑ j ∈ J, conv d h n (j - l)) ^ (1 / p) * ((1 + v) * 2 ^ k) ^ (1 / q) ≤
      ENNReal.ofReal (2 * Real.exp (-(L / ε) + C)) := by
    refine (mul_le_mul' (mul_le_mul' prod_le tpow) occ_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp [L, C, g]
    ring
  have each (s : ℕ) (hs : s ∈ Finset.range n) :
      tail d h s (w / ε) ≤ ENNReal.ofReal (2 * Real.exp (-(α * w ^ 2 / (2 * τ) / ε) + G)) := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · rw [tail_zero (div_pos w0 ε0)]
      exact zero_le
    · have hsn : (s : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hs).le
      refine (cantor_block_gaussian ε0 d0 h0 τ0 hpos (hsn.trans nup) w0.le wD).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      rw [Real.exp_le_exp]
      change -(d / wide d h * w ^ 2 / (2 * τ) / ε) + G ≤ -(α * w ^ 2 / (2 * τ) / ε) + G
      apply add_le_add_left
      apply neg_le_neg
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right αle (sq_nonneg _)) (by positivity)) ε0.le
  have leave : Cap ^ n * (∑ s ∈ Finset.range n, tail d h s (w / ε)) ≤
      ENNReal.ofReal (2 * n * Real.exp (-(Λ / ε) + C)) := by
    have cap : Cap ^ n ≤ ENNReal.ofReal (Real.exp (τ * 3 / ε + 3 * d)) := by
      rw [show Cap = ENNReal.ofReal (Real.exp (d * 3)) from rfl,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      have cmp := mul_le_mul_of_nonneg_right nup (show 0 ≤ d * 3 by positivity)
      have eq : (τ / (ε * d) + 1) * (d * 3) = τ * 3 / ε + 3 * d := by field_simp
      linarith only [cmp, eq]
    have ts := Finset.sum_le_sum each
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ts
    refine (mul_le_mul' cap ts).trans ?_
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have eq : Real.exp (τ * 3 / ε + 3 * d) *
        ((n : ℝ) * (2 * Real.exp (-(α * w ^ 2 / (2 * τ) / ε) + G))) =
        2 * n * Real.exp (-(Λ / ε) + 3 * d + G) := by
      rw [show Real.exp (τ * 3 / ε + 3 * d) *
        ((n : ℝ) * (2 * Real.exp (-(α * w ^ 2 / (2 * τ) / ε) + G))) =
          2 * n * (Real.exp (τ * 3 / ε + 3 * d) *
            Real.exp (-(α * w ^ 2 / (2 * τ) / ε) + G)) by ring, ← Real.exp_add]
      congr 2
      dsimp [Λ]
      ring
    rw [eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    dsimp [C]
    linarith only [Ct0, Co0]
  refine kernel.trans ((add_le_add good leave).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have ex₁ : Real.exp (-(L / ε) + C) ≤ Real.exp (-(min L Λ / ε) + C) := by
    rw [Real.exp_le_exp]
    linarith only [div_le_div_of_nonneg_right (min_le_left L Λ) ε0.le]
  have ex₂ : Real.exp (-(Λ / ε) + C) ≤ Real.exp (-(min L Λ / ε) + C) := by
    rw [Real.exp_le_exp]
    linarith only [div_le_div_of_nonneg_right (min_le_right L Λ) ε0.le]
  have both := add_le_add (mul_le_mul_of_nonneg_left ex₁ (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ex₂ (by positivity : 0 ≤ 2 * (n : ℝ)))
  change 2 * Real.exp (-(L / ε) + C) + 2 * n * Real.exp (-(Λ / ε) + C) ≤
      (2 + 2 * n) * Real.exp (-(min L Λ / ε) + C)
  rw [add_mul]
  exact both

end
end Lip2105

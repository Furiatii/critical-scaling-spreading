import CriticalScaling.Interfaces.InterfaceCosts

/-! Stability of the path comparison under time-integrated, uniform-in-space errors. -/

namespace Lip2105

open MeasureTheory Set OMA.S_arxiv_2105_06985

/-- Approximation by rates with a path sandwich, with arbitrarily small integrated
error on each time window, gives a path sandwich for the original rate. -/
theorem path_sandwich_of_time_approx {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (h0 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (approx : ∀ t ε : ℝ, 0 < t → 0 < ε →
      ∃ (q : Growth) (w : ℝ → ℝ), Measurable (Function.uncurry q) ∧
        GrowthPathSandwich q r0 R ∧ Continuous w ∧
        (∀ s y, |r s y - q s y| ≤ w s) ∧ (∫ s in (0 : ℝ)..t, w s) ≤ ε) :
    GrowthPathSandwich r r0 R := by
  intro t x E μ ht hE hμ
  let ε : ℝ := μ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨q, w, hq, qs, hw, gap, wi⟩ := approx t ε ht hε
  obtain ⟨qm, qp, hqm, hqp, qb, up, low⟩ := qs t x E ε ht hE hε
  have ident (s y : ℝ) : q s y ≤ r s y + w s ∧ r s y ≤ q s y + w s := by
    obtain ⟨h1, h2⟩ := abs_le.mp (gap s y)
    constructor <;> linarith
  have band (s y : ℝ) :
      r0 ≤ qm s y ∧ qm s y ≤ R ∧ r0 ≤ q s y ∧ q s y ≤ R ∧ r0 ≤ qp s y ∧ qp s y ≤ R := by
    obtain ⟨h1, h2, h3, h4⟩ := qb s y
    exact ⟨h1, h2.trans (h3.trans h4), h1.trans h2, h3.trans h4, h1.trans (h2.trans h3), h4⟩
  let lo : Growth := fun s y => max r0 (qm s y - w s)
  let hi : Growth := fun s y => min R (qp s y + w s)
  have hlo : Continuous (Function.uncurry lo) :=
    continuous_const.max (hqm.sub (hw.comp continuous_fst))
  have hhi : Continuous (Function.uncurry hi) :=
    continuous_const.min (hqp.add (hw.comp continuous_fst))
  have horder (s y : ℝ) : r0 ≤ lo s y ∧ lo s y ≤ r s y ∧ r s y ≤ hi s y ∧ hi s y ≤ R := by
    refine ⟨le_max_left _ _, max_le (rb s y).1 ?_, le_min (rb s y).2 ?_, min_le_left _ _⟩
    · linarith only [(qb s y).2.1, (ident s y).1]
    · linarith only [(qb s y).2.2.1, (ident s y).2]
  have wc : IntervalIntegrable w volume 0 t := hw.intervalIntegrable _ _
  have wn (s : ℝ) : 0 ≤ w s := (abs_nonneg _).trans (gap s 0)
  have absB (u : Growth) (bu : ∀ s y, r0 ≤ u s y ∧ u s y ≤ R) (s : ℝ) (_ : 0 ≤ s)
      (y : ℝ) : |u s y| ≤ R := by
    rw [abs_of_nonneg (h0.le.trans (bu s y).1)]
    exact (bu s y).2
  have cmp {u v : Growth}
      (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
      (ub : ∀ s y, r0 ≤ u s y ∧ u s y ≤ R) (vb : ∀ s y, r0 ≤ v s y ∧ v s y ≤ R)
      (hle : ∀ s y, v s y ≤ u s y + w s) (f : Path)
      {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      cost u t f b - cost u t f a ≤ cost v t f b - cost v t f a + ε := by
    have h := cost_le_of_path_errors (f := f) (g := f) (e := 0) ht.le hu hv
      (absB u ub) (absB v vb) wc (fun s _ => wn s)
      (fun _ _ _ _ _ => by simp) (fun s _ => hle (t - s) (f.pos s)) ha hab hb
    linarith only [h, wi]
  have qsmall (s y : ℝ) : r0 ≤ q s y ∧ q s y ≤ R := ⟨(band s y).2.2.1, (band s y).2.2.2.1⟩
  have qmb (s y : ℝ) : r0 ≤ qm s y ∧ qm s y ≤ R := ⟨(band s y).1, (band s y).2.1⟩
  have qpb (s y : ℝ) : r0 ≤ qp s y ∧ qp s y ≤ R := ⟨(band s y).2.2.2.2.1, (band s y).2.2.2.2.2⟩
  have lob (s y : ℝ) : r0 ≤ lo s y ∧ lo s y ≤ R :=
    ⟨(horder s y).1, (horder s y).2.1.trans (rb s y).2⟩
  have hib (s y : ℝ) : r0 ≤ hi s y ∧ hi s y ≤ R :=
    ⟨(rb s y).1.trans (horder s y).2.2.1, (horder s y).2.2.2⟩
  refine ⟨lo, hi, hlo, hhi, horder, ?_, ?_⟩
  · intro f f0 fE
    obtain ⟨g, hg0, hgt, hgE, hg⟩ := up f f0 fE
    refine ⟨g, hg0, hgt, by linarith [show ε = μ / 3 from rfl], ?_⟩
    intro a b ha hab hb
    have h1 := cmp hqp.measurable hhi.measurable qpb hib
      (fun s y => min_le_right R (qp s y + w s)) f ha hab hb
    have h2 := cmp hr hq rb qsmall (fun s y => (ident s y).1) g ha hab hb
    linarith only [h1, h2, hg a b ha hab hb, show ε = μ / 3 from rfl]
  · intro f f0 fE
    obtain ⟨g, hg0, hgt, hgE, hg⟩ := low f f0 fE
    refine ⟨g, hg0, hgt, by linarith [show ε = μ / 3 from rfl], ?_⟩
    intro a b ha hab hb
    have h1 := cmp hq hr qsmall rb (fun s y => (ident s y).2) f ha hab hb
    have h2 := cmp hlo.measurable hqm.measurable lob qmb
      (fun s y => by
        have h := le_max_right r0 (qm s y - w s)
        change qm s y ≤ max r0 (qm s y - w s) + w s
        linarith) g ha hab hb
    linarith only [h1, h2, hg a b ha hab hb, show ε = μ / 3 from rfl]

/-- In particular, the class is closed under uniform approximation inside fixed bounds. -/
theorem path_sandwich_of_uniform_approx {r : Growth} {r0 R : ℝ}
    (hr : Measurable (Function.uncurry r)) (h0 : 0 < r0)
    (rb : ∀ s y, r0 ≤ r s y ∧ r s y ≤ R)
    (approx : ∀ ε > (0 : ℝ), ∃ q : Growth, Measurable (Function.uncurry q) ∧
      GrowthPathSandwich q r0 R ∧ (∀ s y, |r s y - q s y| ≤ ε)) :
    GrowthPathSandwich r r0 R := by
  apply path_sandwich_of_time_approx hr h0 rb
  intro t ε ht hε
  obtain ⟨q, hq, qs, gap⟩ := approx (ε / t) (div_pos hε ht)
  refine ⟨q, fun _ => ε / t, hq, qs, continuous_const, gap, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [mul_comm, div_mul_cancel₀ _ ht.ne']

end Lip2105

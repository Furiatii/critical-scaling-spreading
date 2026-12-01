import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Lipschitz envelopes with an explicit radius of dependence. -/

namespace Lip2105

open Set
open scoped NNReal

private theorem upper_lipschitz_envelope {α : Type*} [PseudoMetricSpace α]
    {r : α → ℝ} {r0 R : ℝ} (hb : ∀ x, r0 ≤ r x ∧ r x ≤ R)
    {m : ℝ≥0} (hm : 0 < m) :
    ∃ q : α → ℝ, LipschitzWith m q ∧ (∀ x, r x ≤ q x ∧ q x ≤ R) ∧
      ∀ x c, (∀ y, dist y x ≤ (R - r0 + 1) / (m : ℝ) → r y ≤ c) → q x ≤ c := by
  let terms (x : α) : Set ℝ := range (fun y : α => r y - (m : ℝ) * dist y x)
  let q (x : α) : ℝ := sSup (terms x)
  have hbound (x : α) : BddAbove (terms x) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (sub_le_self _ (mul_nonneg m.coe_nonneg dist_nonneg)).trans (hb y).2
  have hnear (x : α) : r x ∈ terms x := ⟨x, by simp⟩
  have basic (x : α) : r x ≤ q x ∧ q x ≤ R := by
    refine ⟨le_csSup (hbound x) (hnear x), csSup_le ⟨r x, hnear x⟩ ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (sub_le_self _ (mul_nonneg m.coe_nonneg dist_nonneg)).trans (hb y).2
  have hstep (x y : α) : q x - q y ≤ (m : ℝ) * dist x y := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le ⟨r x, hnear x⟩
    rintro _ ⟨z, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle z x y) m.coe_nonneg
    have h2 : r z - (m : ℝ) * dist z y ≤ q y := le_csSup (hbound y) ⟨z, rfl⟩
    linarith only [h1, h2]
  refine ⟨q, LipschitzWith.of_dist_le_mul fun x y => ?_, basic, ?_⟩
  · rw [Real.dist_eq, abs_le]
    have hxy := hstep x y
    have hyx := hstep y x
    rw [dist_comm y x] at hyx
    exact ⟨by linarith only [hyx], hxy⟩
  · intro x c near
    have hrad : 0 ≤ (R - r0 + 1) / (m : ℝ) := by
      exact div_nonneg (by linarith [(hb x).1, (hb x).2]) m.coe_nonneg
    have hbase : r0 ≤ c := (hb x).1.trans (near x (by simpa using hrad))
    apply csSup_le ⟨r x, hnear x⟩
    rintro _ ⟨y, rfl⟩
    by_cases h : dist y x ≤ (R - r0 + 1) / (m : ℝ)
    · exact (sub_le_self _ (mul_nonneg m.coe_nonneg dist_nonneg)).trans (near y h)
    · have hd := (div_lt_iff₀ (show 0 < (m : ℝ) from by exact_mod_cast hm)).mp (lt_of_not_ge h)
      rw [mul_comm] at hd
      linarith only [hd, hbase, (hb y).2]

/-- The upper and lower envelopes are Lipschitz and respond only to the
range of rates within radius (R - r0 + 1) / m. -/
theorem lipschitz_envelopes {α : Type*} [PseudoMetricSpace α]
    {r : α → ℝ} {r0 R : ℝ} (hb : ∀ x, r0 ≤ r x ∧ r x ≤ R)
    {m : ℝ≥0} (hm : 0 < m) :
    ∃ lo hi : α → ℝ, LipschitzWith m lo ∧ LipschitzWith m hi ∧
      (∀ x, r0 ≤ lo x ∧ lo x ≤ r x ∧ r x ≤ hi x ∧ hi x ≤ R) ∧
      (∀ x c, (∀ y, dist y x ≤ (R - r0 + 1) / (m : ℝ) → c ≤ r y) → c ≤ lo x) ∧
      ∀ x c, (∀ y, dist y x ≤ (R - r0 + 1) / (m : ℝ) → r y ≤ c) → hi x ≤ c := by
  obtain ⟨hi, hlip, hbhi, hlocal⟩ := upper_lipschitz_envelope hb hm
  have hbneg (x : α) : -R ≤ -r x ∧ -r x ≤ -r0 :=
    ⟨neg_le_neg (hb x).2, neg_le_neg (hb x).1⟩
  obtain ⟨neglo, hnLip, hnB, hnLocal⟩ := upper_lipschitz_envelope hbneg hm
  refine ⟨fun x => -neglo x, hi, ?_, hlip, ?_, ?_, hlocal⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, neg_sub_neg, ← Real.dist_eq, dist_comm]
    exact hnLip.dist_le_mul x y
  · intro x
    exact ⟨by simpa only [neg_neg] using neg_le_neg (hnB x).2,
      by simpa only [neg_neg] using neg_le_neg (hnB x).1, (hbhi x).1, (hbhi x).2⟩
  · intro x c near
    have h := hnLocal x (-c) ?_
    · simpa only [neg_neg] using neg_le_neg h
    · intro y hy
      have hrad : -r0 - -R + 1 = R - r0 + 1 := by ring
      rw [hrad] at hy
      exact neg_le_neg (near y hy)

/-- Near an interface, pushing toward the larger trace controls the gap between
the two growth envelopes. A further offset a may be used to avoid the interface. -/
theorem trace_transport_bound
    {left right upper lower η e u v d b a : ℝ}
    (hη : 0 ≤ η) (hb : 0 ≤ b) (hbd : b < d / 2)
    (ha : 0 ≤ a) (had : a < d / 2) (hv : v ≠ 0)
    (up : upper ≤ max left right + e)
    (upL : u < -b → upper ≤ left + e) (upR : b < u → upper ≤ right + e)
    (loL : v < 0 → left - e ≤ lower) (loR : 0 < v → right - e ≤ lower)
    (moveR : η < right - left → v = u + d + a)
    (moveL : η < left - right → v = u - d + a) :
    upper ≤ lower + η + 2 * e := by
  by_cases hR : η < right - left
  · have hLR : left ≤ right := by linarith only [hη, hR]
    by_cases hu : -b ≤ u
    · have hpos : 0 < v := by rw [moveR hR]; linarith only [hu, ha, hb, hbd]
      rw [max_eq_right hLR] at up
      linarith only [up, loR hpos, hη]
    · have hup := upL (lt_of_not_ge hu)
      rcases lt_or_gt_of_ne hv with hneg | hpos
      · linarith only [hup, loL hneg, hη]
      · linarith only [hup, loR hpos, hη, hLR]
  · by_cases hL : η < left - right
    · have hRL : right ≤ left := by linarith only [hη, hL]
      by_cases hu : u ≤ b
      · have hneg : v < 0 := by rw [moveL hL]; linarith only [hu, had, hbd]
        rw [max_eq_left hRL] at up
        linarith only [up, loL hneg, hη]
      · have hup := upR (lt_of_not_ge hu)
        rcases lt_or_gt_of_ne hv with hneg | hpos
        · linarith only [hup, loL hneg, hη, hRL]
        · linarith only [hup, loR hpos, hη]
    · have h1 : max left right ≤ left + η := max_le (by linarith only [hη])
        (by linarith only [not_lt.mp hR])
      have h2 : max left right ≤ right + η := max_le
        (by linarith only [not_lt.mp hL]) (by linarith only [hη])
      rcases lt_or_gt_of_ne hv with hneg | hpos
      · linarith only [up, h1, loL hneg]
      · linarith only [up, h2, loR hpos]

end Lip2105

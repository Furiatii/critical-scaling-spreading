import CriticalScaling.Interfaces.InterfaceEnvelopes
import CriticalScaling.Interfaces.InterfaceField

/-! Local comparison between the rate envelopes in a chart of separated interfaces. -/

namespace Lip2105

open Set
open scoped NNReal

/-- The sign vector identifies an open region and allows either choice on a curve. -/
def InterfaceSide {ι : Type*} (γ : ι → ℝ → ℝ) (p : ℝ × ℝ) (σ : ι → Bool) : Prop :=
  ∀ j, if σ j then γ j p.1 ≤ p.2 else p.2 ≤ γ j p.1

noncomputable def interfaceSideAt {ι : Type*} (γ : ι → ℝ → ℝ) (p : ℝ × ℝ) (j : ι) : Bool :=
  decide (γ j p.1 ≤ p.2)

private theorem side_transport {ι : Type*} {γ : ι → ℝ → ℝ} {p : ℝ × ℝ}
    {σ : ι → Bool} (hσ : InterfaceSide γ p σ) (j : ι) {s y b : ℝ}
    (move : |p.2 - y| + |γ j p.1 - γ j s| ≤ b) (gap : b < |y - γ j s|) :
    σ j = interfaceSideAt γ (s, y) j := by
  have v := abs_le.mp (le_refl |p.2 - y|)
  have g := abs_le.mp (le_refl |γ j p.1 - γ j s|)
  by_cases h : γ j s ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at gap
    have sign : γ j p.1 < p.2 := by linarith only [v.1, g.2, move, gap]
    have hh := hσ j
    cases bσ : σ j
    · simp [bσ] at hh
      exact False.elim ((not_le_of_gt sign) hh)
    · simp [interfaceSideAt, h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at gap
    have sign : p.2 < γ j p.1 := by linarith only [v.2, g.1, move, gap]
    have hh := hσ j
    cases bσ : σ j
    · simp [interfaceSideAt, h]
    · simp [bσ] at hh
      exact False.elim ((not_le_of_gt sign) hh)

private theorem sideAt_mem {ι : Type*} (γ : ι → ℝ → ℝ) (p : ℝ × ℝ) :
    InterfaceSide γ p (interfaceSideAt γ p) := by
  intro j
  unfold interfaceSideAt
  by_cases h : γ j p.1 ≤ p.2
  · simp [h]
  · simpa [h] using (le_of_not_ge h)

/-- A curve chart supplies an upper trace at every point and gives the exact
rate of the side on open regions. The quantitative comparison below only
uses oscillation of the continuous region extensions inside two balls. -/
theorem separated_local_envelope_comparison {ι : Type*} [DecidableEq ι]
    {γ : ι → ℝ → ℝ} {Q : (ι → Bool) → ℝ × ℝ → ℝ} {r lo hi : ℝ × ℝ → ℝ}
    {s y z a δ b τ ρ η e : ℝ} {L : ℝ≥0}
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha' : a < δ / 2) (hb : 0 ≤ b)
    (hτ : τ = (1 + (L : ℝ)) * b) (hthin : τ < δ / 2) (hsep : 6 * δ < ρ)
    (hη : 0 ≤ η) (_he : 0 ≤ e)
    (hγ : ∀ j, LipschitzWith L (γ j))
    (sep : ∀ i j, i ≠ j → ρ ≤ |γ i s - γ j s|)
    (hz : |z - y| ≤ δ + a) (away : ∀ j, τ < |z - γ j s|)
    (upper : ∀ c, (∀ p, dist p (s, y) ≤ b → r p ≤ c) → hi (s, y) ≤ c)
    (lower : ∀ c, (∀ p, dist p (s, z) ≤ b → c ≤ r p) → c ≤ lo (s, z))
    (regionUpper : ∀ p, dist p (s, y) ≤ b →
      ∃ σ, InterfaceSide γ p σ ∧ r p ≤ Q σ p)
    (regionLower : ∀ p, dist p (s, z) ≤ b → (∀ j, p.2 ≠ γ j p.1) →
      ∀ σ, InterfaceSide γ p σ → Q σ p ≤ r p)
    (osc : ∀ σ p w, (dist p (s, y) ≤ b ∨ dist p (s, z) ≤ b) →
      (w = (s, y) ∨ ∃ j, |y - γ j s| ≤ 3 * δ ∧ w = (s, γ j s)) →
      |Q σ p - Q σ w| ≤ e)
    (moveR : ∀ j, |y - γ j s| ≤ 3 * δ →
      η < Q (Function.update (interfaceSideAt γ (s, y)) j true) (s, γ j s) -
        Q (Function.update (interfaceSideAt γ (s, y)) j false) (s, γ j s) → z = y + δ + a)
    (moveL : ∀ j, |y - γ j s| ≤ 3 * δ →
      η < Q (Function.update (interfaceSideAt γ (s, y)) j false) (s, γ j s) -
        Q (Function.update (interfaceSideAt γ (s, y)) j true) (s, γ j s) → z = y - δ + a) :
    hi (s, y) ≤ lo (s, z) + η + 2 * e := by
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have move {p : ℝ × ℝ} {v : ℝ} (hp : dist p (s, v) ≤ b) (j : ι) :
      |p.2 - v| + |γ j p.1 - γ j s| ≤ τ := by
    rw [Prod.dist_eq, max_le_iff] at hp
    have hd := (hγ j).dist_le_mul p.1 s
    have hx : |p.2 - v| ≤ b := by simpa only [Real.dist_eq] using hp.2
    have ht := hd.trans (mul_le_mul_of_nonneg_left hp.1 L.coe_nonneg)
    rw [Real.dist_eq] at ht
    rw [hτ]
    linarith only [hx, ht]
  have lowerOpen {p : ℝ × ℝ} (hp : dist p (s, z) ≤ b) (j : ι) :
      p.2 ≠ γ j p.1 := by
    intro heq
    have h1 := abs_sub_le z p.2 (γ j s)
    rw [abs_sub_comm z p.2] at h1
    have h2 := move hp j
    rw [heq] at h1 h2
    linarith only [h1, h2, away j]
  have lowerSide {p : ℝ × ℝ} (hp : dist p (s, z) ≤ b) (j : ι) :
      interfaceSideAt γ p j = interfaceSideAt γ (s, z) j :=
    side_transport (sideAt_mem γ p) j (move hp j) (away j)
  have lowerFar {p : ℝ × ℝ} (hp : dist p (s, z) ≤ b)
      (i : ι) (hf : 3 * δ < |y - γ i s|) :
      interfaceSideAt γ p i = interfaceSideAt γ (s, y) i := by
    apply side_transport (sideAt_mem γ p) (b := τ + δ + a)
    · have h := abs_sub_le p.2 z y
      linarith only [h, move hp i, hz]
    · linarith only [hthin, ha', hf, hδ]
  by_cases near : ∃ j, |y - γ j s| ≤ 3 * δ
  · obtain ⟨j, hj⟩ := near
    let side (q : Bool) := Function.update (interfaceSideAt γ (s, y)) j q
    let val (q : Bool) := Q (side q) (s, γ j s)
    have far (i : ι) (hne : i ≠ j) : 3 * δ < |y - γ i s| := by
      have h := abs_sub_le (γ i s) y (γ j s)
      rw [abs_sub_comm (γ i s) y] at h
      linarith only [h, hj, sep i j hne, hsep]
    have upperEq {p : ℝ × ℝ} (hp : dist p (s, y) ≤ b) {σ}
        (hσ : InterfaceSide γ p σ) : σ = side (σ j) := by
      funext i
      by_cases hij : i = j
      · simp [side, hij]
      · change _ = Function.update (interfaceSideAt γ (s, y)) j _ i
        rw [Function.update_of_ne hij]
        exact side_transport hσ i (move hp i) (by linarith only [far i hij, hthin, hδ])
    have lowEq {p : ℝ × ℝ} (hp : dist p (s, z) ≤ b) :
        interfaceSideAt γ p = side (interfaceSideAt γ (s, z) j) := by
      funext i
      by_cases hij : i = j
      · simp only [side, hij, Function.update_self]
        exact lowerSide hp j
      · change _ = Function.update (interfaceSideAt γ (s, y)) j _ i
        rw [Function.update_of_ne hij]
        exact lowerFar hp i (far i hij)
    have upNear {q : Bool} (hbit : interfaceSideAt γ (s, y) j = q)
        (hgap : τ < |y - γ j s|) : hi (s, y) ≤ val q + e := by
      apply upper
      intro p hp
      obtain ⟨σ, hσ, hru⟩ := regionUpper p hp
      have hq := side_transport hσ j (move hp j) hgap
      rw [hbit] at hq
      rw [upperEq hp hσ, hq] at hru
      have ho := (abs_le.mp (osc (side q) p (s, γ j s) (Or.inl hp)
        (Or.inr ⟨j, hj, rfl⟩))).2
      dsimp [val]
      linarith only [hru, ho]
    have loNear : val (interfaceSideAt γ (s, z) j) - e ≤ lo (s, z) := by
      apply lower
      intro p hp
      have hrl := regionLower p hp (lowerOpen hp) (interfaceSideAt γ p) (sideAt_mem γ p)
      rw [lowEq hp] at hrl
      have ho := (abs_le.mp (osc (side (interfaceSideAt γ (s, z) j)) p (s, γ j s) (Or.inr hp)
        (Or.inr ⟨j, hj, rfl⟩))).1
      dsimp [val]
      linarith only [hrl, ho]
    apply trace_transport_bound (u := y - γ j s) (v := z - γ j s)
      (d := δ) (b := τ) (a := a) (left := val false) (right := val true)
      hη hτ0 hthin ha ha' (by
        intro hn
        have h := away j
        rw [hn, abs_zero] at h
        exact (not_lt_of_ge hτ0) h)
    · apply upper
      intro p hp
      obtain ⟨σ, hσ, hru⟩ := regionUpper p hp
      rw [upperEq hp hσ] at hru
      have he1 := (abs_le.mp (osc (side (σ j)) p (s, γ j s) (Or.inl hp)
        (Or.inr ⟨j, hj, rfl⟩))).2
      have h1 : val (σ j) ≤ max (val false) (val true) := by
        cases σ j
        · exact le_max_left _ _
        · exact le_max_right _ _
      dsimp [val] at h1
      dsimp [val]
      linarith only [hru, he1, h1]
    · intro h
      have hh : ¬γ j s ≤ y := by linarith only [h, hτ0]
      exact upNear (by simp [interfaceSideAt, hh])
        (by rw [abs_of_neg (by linarith only [h, hτ0])]; linarith only [h])
    · intro h
      have hh : γ j s ≤ y := by linarith only [h, hτ0]
      exact upNear (by simp [interfaceSideAt, hh])
        (by rwa [abs_of_pos (by linarith only [h, hτ0])])
    · intro h
      have hh : ¬γ j s ≤ z := by linarith only [h]
      simpa [interfaceSideAt, hh] using loNear
    · intro h
      have hh : γ j s ≤ z := by linarith only [h]
      simpa [interfaceSideAt, hh] using loNear
    · intro h
      have h1 := moveR j hj h
      linarith only [h1]
    · intro h
      have h1 := moveL j hj h
      linarith only [h1]
  · let σ := interfaceSideAt γ (s, y)
    have hfar (j : ι) : 3 * δ < |y - γ j s| := not_le.mp (fun hj => near ⟨j, hj⟩)
    have hu : hi (s, y) ≤ Q σ (s, y) + e := by
      apply upper
      intro p hp
      obtain ⟨σ', hσ', hru⟩ := regionUpper p hp
      have heq : σ' = σ := by
        funext j
        exact side_transport hσ' j (move hp j) (by linarith only [hfar j, hthin, hδ])
      rw [heq] at hru
      have he1 := (abs_le.mp (osc σ p (s, y) (Or.inl hp) (Or.inl rfl))).2
      linarith only [hru, he1]
    have hl : Q σ (s, y) - e ≤ lo (s, z) := by
      apply lower
      intro p hp
      have hrl := regionLower p hp (lowerOpen hp) (interfaceSideAt γ p) (sideAt_mem γ p)
      have heq : interfaceSideAt γ p = σ := funext fun j => lowerFar hp j (hfar j)
      rw [heq] at hrl
      have he1 := (abs_le.mp (osc σ p (s, y) (Or.inr hp) (Or.inl rfl))).1
      linarith only [hrl, he1]
    linarith only [hu, hl, hη]

end Lip2105

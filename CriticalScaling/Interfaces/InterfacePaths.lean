import CriticalScaling.Interfaces.InterfaceCosts

/-! Constructing a geometric path perturbation and turning its estimates into
a sandwich for the two continuous growth envelopes. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985

/-- Package a displacement with a locally square-integrable derivative as a path. -/
theorem exists_path_of_ac {g u : ℝ → ℝ}
    (hac : ∀ s : ℝ, 0 ≤ s → AbsolutelyContinuousOnInterval g 0 s)
    (hL : ∀ s : ℝ, 0 ≤ s → MemLp u 2 (volume.restrict (Icc 0 s)))
    (hder : ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ a ∂volume.restrict (Icc 0 s), HasDerivAt g (u a) a) :
    ∃ p : Path, p.pos = g ∧ p.velocity = u := by
  have hprim (s : ℝ) (hs : 0 ≤ s) :
      g s = g 0 + ∫ a in (0 : ℝ)..s, u a := by
    have heq : (∫ a in (0 : ℝ)..s, deriv g a) = ∫ a in (0 : ℝ)..s, u a := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hsub : volume.restrict (uIoc (0 : ℝ) s) ≤ volume.restrict (Icc 0 s) := by
        apply Measure.restrict_mono _ le_rfl
        rw [← uIcc_of_le hs]
        exact uIoc_subset_uIcc
      have h : ∀ᵐ a ∂volume.restrict (uIoc (0 : ℝ) s), HasDerivAt g (u a) a :=
        ae_mono hsub (hder s hs)
      exact h.mono fun _ hh => hh.deriv
    rw [← heq, (hac s hs).integral_deriv_eq_sub]
    ring
  exact ⟨⟨g, u, hL, hprim⟩, rfl, rfl⟩

/-- A two-sided approximation follows from a single path comparison, from
the majorant to the minorant. The comparison can discard a measurable
set of times and quantify the price of moving the path. -/
theorem transfers_of_envelope_displacement
    {r lo hi : Growth} {r0 R t x E μ ξ B d : ℝ}
    (ht : 0 ≤ t) (h0 : 0 ≤ r0) (hξ : 0 < ξ) (hd : 0 ≤ d)
    (hr : Measurable (Function.uncurry r))
    (hl : Measurable (Function.uncurry lo)) (hu : Measurable (Function.uncurry hi))
    (hb : ∀ s y, r0 ≤ lo s y ∧ lo s y ≤ r s y ∧ r s y ≤ hi s y ∧ hi s y ≤ R)
    (hmove : ∀ f : Path, f.pos 0 = x → energy f t ≤ E →
      ∃ (g : Path) (S : Set ℝ),
        g.pos 0 = f.pos 0 ∧ g.pos t = f.pos t ∧ MeasurableSet S ∧ S ⊆ Icc 0 t ∧
        (∫ s in (0 : ℝ)..t, (g.velocity s - f.velocity s)^2 / 2) ≤ B ∧
        (ξ * E + (1 + 1 / ξ) * B + (t * d + (volume S).toReal * R) ≤ μ) ∧
        ∀ s ∈ Icc 0 t, t - s ∉ S → hi (t - s) (f.pos s) ≤ lo (t - s) (g.pos s) + d) :
    PathCostTransfer hi r t x E μ ∧ PathCostTransfer r lo t x E μ := by
  have bl (s y : ℝ) : 0 ≤ lo s y ∧ lo s y ≤ R :=
    ⟨h0.trans (hb s y).1, (hb s y).2.1.trans ((hb s y).2.2.1.trans (hb s y).2.2.2)⟩
  have br (s y : ℝ) : 0 ≤ r s y ∧ r s y ≤ R :=
    ⟨(bl s y).1.trans (hb s y).2.1, (hb s y).2.2.1.trans (hb s y).2.2.2⟩
  have bu (s y : ℝ) : 0 ≤ hi s y ∧ hi s y ≤ R :=
    ⟨(br s y).1.trans (hb s y).2.2.1, (hb s y).2.2.2⟩
  have hR : 0 ≤ R := (bl 0 0).1.trans (bl 0 0).2
  have transfer {p q : Growth}
      (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
      (bp : ∀ s y, lo s y ≤ p s y ∧ p s y ≤ R)
      (bq : ∀ s y, 0 ≤ q s y ∧ q s y ≤ hi s y) :
      PathCostTransfer q p t x E μ := by
    intro f hf hE
    obtain ⟨g, S, hg0, hgt, hS, hSt, hB, budget, comparison⟩ := hmove f hf hE
    have energetics (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
        energy g b - energy g a ≤
          energy f b - energy f a + ξ * E + (1 + 1 / ξ) * B :=
      energy_le_of_velocity_error hξ hE hB ha hab hb
    have he := energetics 0 t le_rfl ht le_rfl
    rw [energy_zero, energy_zero, sub_zero, sub_zero] at he
    have extra : 0 ≤ t * d + (volume S).toReal * R :=
      add_nonneg (mul_nonneg ht hd) (mul_nonneg ENNReal.toReal_nonneg hR)
    refine ⟨g, hg0, hgt, by linarith only [he, hE, extra, budget], ?_⟩
    intro a b ha hab hbt
    have hcost := cost_le_of_bad_times (f := f) (g := g) (e := ξ * E + (1 + 1 / ξ) * B)
      ht hR hd hp hq
      (fun s _ y => ⟨(bl s y).1.trans (bp s y).1, (bp s y).2⟩)
      (fun s _ y => ⟨(bq s y).1, (bq s y).2.trans (bu s y).2⟩)
      hS hSt (fun a b ha hab hb => by simpa only [add_assoc] using energetics a b ha hab hb)
      (fun s hs hn => (bq (t - s) (f.pos s)).2.trans
        ((comparison s hs hn).trans (add_le_add_left (bp (t - s) (g.pos s)).1 d)))
      ha hab hbt
    linarith only [hcost, budget]
  exact ⟨transfer hr hu (fun s y => ⟨(hb s y).2.1, (br s y).2⟩)
    (fun s y => ⟨(bu s y).1, le_rfl⟩),
    transfer hl hr (fun s y => ⟨le_rfl, (bl s y).2⟩)
      (fun s y => ⟨(br s y).1, (hb s y).2.2.1⟩)⟩

end Lip2105

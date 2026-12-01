import CriticalScaling.Continuous.PiecewiseInTime

/-! Changes at finitely many times preserve both the cutoff value and the particle limit. -/

namespace Lip2105

open MeasureTheory Set Filter OMA.S_arxiv_2105_06985
open scoped Topology

/-- Ignoring a countable set of times preserves the action, even for paths that spend
positive time at a fixed spatial point. -/
theorem action_eq_off_countable_times {r q : Growth} {S : Set ℝ} (hS : S.Countable)
    (agree : ∀ u ∉ S, ∀ y, r u y = q u y) (t : ℝ) (z : Path) (a b : ℝ) :
    action r t z a b = action q t z a b := by
  unfold action
  apply intervalIntegral.integral_congr_ae
  have hnull := (hS.image (fun s => t - s)).ae_notMem (volume : Measure ℝ)
  filter_upwards [hnull] with s hs _
  have htime : t - s ∉ S := by
    intro h
    exact hs ⟨t - s, h, by ring⟩
  rw [agree (t - s) htime]

/-- The whole stopping game is insensitive to changes at countably many times. -/
theorem cutoffValue_eq_off_countable_times {r q : Growth} {S : Set ℝ} (hS : S.Countable)
    (agree : ∀ u ∉ S, ∀ y, r u y = q u y) (κ t x : ℝ) :
    cutoffValue r κ t x = cutoffValue q κ t x := by
  simp only [cutoffValue, action_eq_off_countable_times hS agree]

/-- With finitely many exceptional time slices, a modification of a continuous rate
has the same critical profile as the original rate. -/
theorem finite_time_modification_solution {r q : Growth} {r0 R : ℝ}
    (hm : Measurable (Function.uncurry r)) (hqc : ContinuousRate q)
    (h0 : 0 < r0) (hb : ∀ s : ℝ, 0 ≤ s → ∀ y, r0 ≤ r s y ∧ r s y ≤ R)
    (S : Finset ℝ) (agree : ∀ u ∉ S, ∀ y, r u y = q u y) :
    Conclusion r ∧ ∀ κ t x, cutoffValue r κ t x = cutoffValue q κ t x := by
  refine ⟨off_times_solution hm h0 ⟨hb, fun _ _ => ⟨S, ?_⟩⟩, ?_⟩
  · intro s hs hsS y
    have hopen : IsOpen (Prod.fst ⁻¹' ((S : Set ℝ)ᶜ) : Set (ℝ × ℝ)) :=
      S.finite_toSet.isClosed.isOpen_compl.preimage continuous_fst
    have hnear : Prod.fst ⁻¹' ((S : Set ℝ)ᶜ) ∈ 𝓝 (s, y) := hopen.mem_nhds hsS
    have heq : Function.uncurry r =ᶠ[𝓝 (s, y)] Function.uncurry q :=
      (show ∀ᶠ p : ℝ × ℝ in 𝓝 (s, y), p.1 ∉ S from hnear).mono
        fun p hp => agree p.1 hp p.2
    exact (hqc.1 (s, y) ⟨hs.1, mem_univ _⟩).congr_of_eventuallyEq_of_mem
      (heq.filter_mono nhdsWithin_le_nhds) ⟨hs.1, mem_univ _⟩
  · exact cutoffValue_eq_off_countable_times S.finite_toSet.countable
      (fun u hu => agree u hu)

end Lip2105

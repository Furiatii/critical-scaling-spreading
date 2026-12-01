import CriticalScaling.Counterexamples.MeshSampleRate
import CriticalScaling.Counterexamples.SamplingMesh

/-! A good Borel rate for which the critical log-density has no
mesh-independent limit, even in the iterated sense of Section 1.2. -/

namespace MeshSampling2105

open Set Filter MeasureTheory OMA.S_arxiv_2105_06985 Lip2105
open scoped Topology ENNReal

noncomputable section
open Classical

/-- Environmental scaling at the counterexample cutoff. -/
def scale (K : ℕ) : ℝ := 3 / Real.log (K : ℝ)

private lemma scale_pos {K : ℕ} (hK : 2 ≤ K) : 0 < scale K := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  exact div_pos (by norm_num) (Real.log_pos (by linarith only [hK']))

private def dyadicStep (n : ℕ) : ℝ := (1 / 2) ^ n

/-- These times contain every reproduction time for every capacity on each
dyadic mesh. The set is fixed before taking the population limit. -/
def sampledTimes : Set ℝ :=
  range fun p : ℕ × ℕ × ℕ => scale (p.2.1 + 2) * (p.2.2 : ℝ) * dyadicStep p.1

lemma sampledTimes_countable : sampledTimes.Countable := countable_range _

def sampledRate : Growth := fun s y => if s ∈ sampledTimes then high s y else low s y

theorem sampledRate_measurable : Measurable (Function.uncurry sampledRate) := by
  exact Measurable.ite (sampledTimes_countable.measurableSet.preimage measurable_fst)
    high_continuous.measurable low_continuous.measurable

theorem sampledRate_good : GoodGrowthAt sampledRate 0 := by
  apply good_of_between
  intro s _ y
  unfold sampledRate
  split
  · exact ⟨(bounds s y).2.1, le_rfl⟩
  · exact ⟨le_rfl, (bounds s y).2.1⟩

theorem sampled_action_eq_low (t : ℝ) (z : Path) (a b : ℝ) :
    action sampledRate t z a b = action low t z a b := by
  unfold action
  refine Arxiv2105Sampling.intervalIntegral_eq_of_countable_times
    (sampledTimes_countable.image (fun s => t - s)) ?_ a b
  intro u hu
  have h : t - u ∉ sampledTimes := by
    intro hs
    exact hu ⟨t - u, hs, by ring⟩
  simp only [sampledRate, if_neg h]

theorem sampled_value_top : cutoffValue sampledRate 3 1 3 = ⊤ := by
  have h : cutoffValue sampledRate 3 1 3 = cutoffValue low 3 1 3 := by
    unfold cutoffValue
    simp_rw [sampled_action_eq_low]
  exact h.trans low_value_top

/-- One fixed reproduction family, one observation point and the same
quantifier order as the neighbourhood condition of the proposed theorem. -/
def HasMeshLimit (r : Growth) (v : EReal) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
        ∃ K₀ : ℕ, ∀ K : ℕ, max 2 K₀ ≤ K →
          tapeLaw r (Refute2105.law dt) (scale K) dt dx
            {ω | logDensity 3 dt dx 1 3 K ω ∉ U} < ENNReal.ofReal η

private lemma tape_eq_of_samples {r q : Growth} (ν : OffspringLaw) (ε dt dx : ℝ)
    (eq : ∀ (k : ℕ) (i : ℤ), r (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx) =
      q (ε * (k : ℝ) * dt) (ε * (i : ℝ) * dx)) :
    tapeLaw r ν ε dt dx = tapeLaw q ν ε dt dx := by
  have hf : factorLaw r ν ε dt dx = factorLaw q ν ε dt dx := by
    funext i
    simp only [factorLaw, eq i.1 i.2.1]
  unfold tapeLaw
  rw [hf]

/-- Arbitrarily fine meshes on which two environments have the same law. -/
def HasMatchingMeshes (r q : Growth) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ dt dx : ℝ, 0 < dt ∧ dt < δ ∧ 0 < dx ∧ dx < δ * dt ∧
    ∀ K : ℕ, 2 ≤ K →
      tapeLaw r (Refute2105.law dt) (scale K) dt dx =
        tapeLaw q (Refute2105.law dt) (scale K) dt dx

/-- Dyadic meshes sample the upper environment. -/
theorem matching_high : HasMatchingMeshes sampledRate high := by
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  let d := dyadicStep n
  have hd : 0 < d := by dsimp [d, dyadicStep]; positivity
  have hdδ : d < δ := hn
  refine ⟨d, d * d, hd, hdδ, mul_pos hd hd, mul_lt_mul_of_pos_right hdδ hd, ?_⟩
  intro K hK
  apply tape_eq_of_samples
  intro k i
  have hs : scale K * (k : ℝ) * d ∈ sampledTimes := by
    refine ⟨(n, K - 2, k), ?_⟩
    change scale (K - 2 + 2) * (k : ℝ) * d = _
    rw [Nat.sub_add_cancel hK]
  simp only [sampledRate, if_pos hs]

/-- Meshes avoiding the countable set sample the lower environment. -/
theorem matching_low : HasMatchingMeshes sampledRate low := by
  intro δ hδ
  obtain ⟨d, hd, avoid⟩ := Arxiv2105Sampling.exists_avoiding_step sampledTimes_countable
    (fun K => scale (K + 2)) (fun K => scale_pos (by omega)) hδ
  refine ⟨d, d * d, hd.1, hd.2, mul_pos hd.1 hd.1, mul_lt_mul_of_pos_right hd.2 hd.1, ?_⟩
  intro K hK
  apply tape_eq_of_samples
  intro k i
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    unfold sampledRate
    split
    · exact time_zero_eq _
    · rfl
  · have h := avoid (K - 2) k (Nat.pos_of_ne_zero h0)
    rw [Nat.sub_add_cancel hK] at h
    simp only [sampledRate, if_neg h]

private lemma continuous_hasMeshLimit (q : Growth)
    (hqm : Measurable (Function.uncurry q)) (hqc : ContinuousRate q) :
    HasMeshLimit q (cutoffValue q 3 1 3) := by
  intro U hU η hη
  obtain ⟨δ, hδ, h⟩ := (continuous_solution q hqm hqc 3 (by norm_num) 1 zero_le_one 3).2 U hU η hη
  exact ⟨δ, hδ, fun dt dx hd hdδ hx hxδ =>
    h dt dx hd hdδ hx hxδ (Refute2105.law dt) (Refute2105.law_valid hd)⟩

private lemma matching_unique_limit {r q : Growth} {u v : EReal}
    (h : HasMatchingMeshes r q) (hr : HasMeshLimit r u) (hq : HasMeshLimit q v) :
    u = v := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hdUV⟩ := t2_separation_nhds hne
  obtain ⟨δr, hδr, nearR⟩ := hr U hU (1 / 2) (by norm_num)
  obtain ⟨δq, hδq, nearQ⟩ := hq V hV (1 / 2) (by norm_num)
  obtain ⟨dt, dx, hd, hdδ, hx, hxδ, same⟩ := h (min δr δq) (lt_min hδr hδq)
  have hδxr : dx < δr * dt := hxδ.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)
  have hδxq : dx < δq * dt := hxδ.trans_le
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le)
  obtain ⟨Kr, hKr⟩ := nearR dt dx hd (hdδ.trans_le (min_le_left _ _)) hx hδxr
  obtain ⟨Kq, hKq⟩ := nearQ dt dx hd (hdδ.trans_le (min_le_right _ _)) hx hδxq
  let K := max (max 2 Kr) (max 2 Kq)
  have h2 : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hsame := same K h2
  let P := tapeLaw r (Refute2105.law dt) (scale K) dt dx
  let A : Set Tape := {ω | logDensity 3 dt dx 1 3 K ω ∉ U}
  let B : Set Tape := {ω | logDensity 3 dt dx 1 3 K ω ∉ V}
  have hA : P A < ENNReal.ofReal (1 / 2) := hKr K (le_max_left _ _)
  have hB : P B < ENNReal.ofReal (1 / 2) := by
    change tapeLaw r (Refute2105.law dt) (scale K) dt dx B < _
    rw [hsame]
    exact hKq K (le_max_right _ _)
  have cover : A ∪ B = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hω : logDensity 3 dt dx 1 3 K ω ∈ U
    · exact Or.inr (fun h' => Set.disjoint_left.mp hdUV hω h')
    · exact Or.inl hω
  have hone : P univ = 1 := by unfold P tapeLaw; exact measure_univ
  have hsum : (1 : ℝ≥0∞) ≤ P A + P B := by
    rw [← hone, ← cover]
    exact measure_union_le _ _
  have hlt := ENNReal.add_lt_add hA hB
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hlt
  norm_num at hlt
  exact (hsum.trans_lt hlt).false

/-- There is no mesh-independent limit in probability at (t,x,κ)=(1,3,3),
even allowing a limit unrelated to the conjectured variational formula. -/
theorem no_mesh_independent_limit : ¬ ∃ v : EReal, HasMeshLimit sampledRate v := by
  rintro ⟨v, h⟩
  have hlow := matching_unique_limit matching_low h
    (continuous_hasMeshLimit low low_continuous.measurable low_continuousRate)
  have hhigh := matching_unique_limit matching_high h
    (continuous_hasMeshLimit high high_continuous.measurable high_continuousRate)
  rw [low_value_top] at hlow
  rw [high_value_eq] at hhigh
  exact (EReal.coe_lt_top (5 / 2 : ℝ)).ne (hhigh.symm.trans hlow)

/-- Uniform joint convergence over the same mesh range would imply the
iterated neighbourhood condition and therefore also fails. -/
theorem no_joint_mesh_limit :
    ¬ ∃ v : EReal, ∀ U ∈ 𝓝 v, ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ,
        ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
          ∀ K : ℕ, max 2 K₀ ≤ K →
            tapeLaw sampledRate (Refute2105.law dt) (scale K) dt dx
              {ω | logDensity 3 dt dx 1 3 K ω ∉ U} < ENNReal.ofReal η := by
  rintro ⟨v, joint⟩
  apply no_mesh_independent_limit
  refine ⟨v, fun U hU η hη => ?_⟩
  obtain ⟨δ, hδ, K₀, h⟩ := joint U hU η hη
  exact ⟨δ, hδ, fun dt dx hd hdδ hx hxδ => ⟨K₀, h dt dx hd hdδ hx hxδ⟩⟩

/-- The mesh-dependence witness also refutes the exact formalized claim. -/
theorem disproof_by_mesh_dependence : ¬ (type_of% @OMA.S_arxiv_2105_06985.main) := by
  intro claim
  apply no_mesh_independent_limit
  refine ⟨cutoffValue sampledRate 3 1 3, ?_⟩
  intro U hU η hη
  obtain ⟨δ, hδ, h⟩ := (claim sampledRate sampledRate_measurable sampledRate_good
    3 (by norm_num) 1 zero_le_one 3).2 U hU η hη
  exact ⟨δ, hδ, fun dt dx hd hdδ hx hxδ =>
    h dt dx hd hdδ hx hxδ (Refute2105.law dt) (Refute2105.law_valid hd)⟩

end

end MeshSampling2105

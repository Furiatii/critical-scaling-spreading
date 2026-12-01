import CriticalScaling.Model.Base

/-!
# Spreading speed of locally regulated population models in macroscopically heterogeneous environments

Source: https://arxiv.org/html/2105.06985v3, §§1.1–1.2.
Conjecture of Pascal Maillard, Gaël Raoul and Julie Tourniaire.
Credit: @Furiatii

The microscopic update is reproduction, clipping at K at each source site, then
independent migration. The statement uses the point-source logarithmic initial
condition of (1.8). Its microscopic representative is K individuals at the
origin. Section 1.1 allows much sparser starts for its different front theorem.

Section 1.2 leaves the mode of convergence and the order of mesh refinement
implicit. Here the extended-real log density converges pointwise in probability,
with the population limit taken at fixed mesh before Δt and Δx / Δt tend to zero.
The latter is the vanishing-mesh version of the mesh control in Theorem 1.
Integer capacities K ≥ 2 are used, and ε = κ / log K is exact. Time and space
cells use their lower lattice endpoints. These choices are for reviewer attention.

In the variational expression the stopping times take values in [0,t] as in
the discussion of (1.9). Suffixes start in [0,τ(z)] and obey the strict cutoff.
Growth is Borel so the actions along continuous paths are Lebesgue integrals.
Definition 4 permits discontinuous good rates. This file records that formulation;
the choices made where the source is informal are listed in the repository README.
-/

namespace OMA.S_arxiv_2105_06985

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

abbrev Growth := ℝ → ℝ → ℝ
abbrev OffspringLaw := ℝ → PMF ℕ

def SmoothGrowth (r : Growth) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
  ∃ Bt Bx : ℝ, ∀ s : ℝ, 0 < s → ∀ y : ℝ,
    |deriv (fun u : ℝ => r u y) s| ≤ Bt ∧ |deriv (r s) y| ≤ Bx

def CauchyTrajectory (r : Growth) (x₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  z 0 = x₀ ∧ ContinuousOn z (Ici 0) ∧
    ∀ s : ℝ, 0 < s → HasDerivAt z (Real.sqrt (2 * r s (z s))) s

/-- Definition 4, applied to the initial position x₀ in (1.5). -/
def GoodGrowthAt (r : Growth) (x₀ : ℝ) : Prop :=
  ∃ (rMin rMax : ℝ) (rLower rUpper : ℕ → Growth)
      (zLower zUpper : ℕ → ℝ → ℝ),
    0 < rMin ∧ rMin < rMax ∧
    (∀ n : ℕ,
      SmoothGrowth (rLower n) ∧ SmoothGrowth (rUpper n) ∧
      CauchyTrajectory (rLower n) x₀ (zLower n) ∧
      CauchyTrajectory (rUpper n) x₀ (zUpper n) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ,
        rMin ≤ rLower n s y ∧ rLower n s y ≤ r s y ∧
        r s y ≤ rUpper n s y ∧ rUpper n s y ≤ rMax) ∧
    ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, |zLower n s - zUpper n s| < η

/-- The stochastic order, no extinction at one birth, and mean used for §1.1. -/
def ValidOffspring (ν : OffspringLaw) (dt : ℝ) : Prop :=
  (∀ a : ℝ, 0 < a →
    ν a 0 = 0 ∧ (∑' k : ℕ, (k : ℝ≥0∞) * ν a k) = ENNReal.ofReal (1 + a * dt)) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ j : ℕ,
    (ν a).toMeasure (Ici j) ≤ (ν b).toMeasure (Ici j)

/-- A concrete representation of H¹_loc paths on the nonnegative time axis. -/
structure Path where
  pos : ℝ → ℝ
  velocity : ℝ → ℝ
  locallySquareIntegrable :
    ∀ s : ℝ, 0 ≤ s → MemLp velocity 2 (volume.restrict (Icc 0 s))
  primitive :
    ∀ s : ℝ, 0 ≤ s → pos s = pos 0 + ∫ u in (0 : ℝ)..s, velocity u

def IsStoppingRule (t : ℝ) (τ : Path → ℝ) : Prop :=
  (∀ z, 0 ≤ τ z ∧ τ z ≤ t) ∧
  ∀ (z w : Path) (s : ℝ), s ∈ Icc (0 : ℝ) t → τ z ≤ s →
    (∀ u ∈ Icc (0 : ℝ) s, z.pos u = w.pos u) → τ z = τ w

def action (r : Growth) (t : ℝ) (z : Path) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (z.velocity s) ^ 2 / 2 - r (t - s) (z.pos s)

/-- Section 1.2, with the infimum of an empty set interpreted as +∞. -/
def cutoffValue (r : Growth) (κ t x : ℝ) : EReal :=
  sSup (Set.range fun τ : {τ : Path → ℝ // IsStoppingRule t τ} =>
    sInf {v : EReal | ∃ z : Path, z.pos 0 = x ∧ z.pos t = 0 ∧
      (∀ a ∈ Icc (0 : ℝ) (τ.val z), action r t z a (τ.val z) < κ) ∧
      v = (action r t z 0 (τ.val z) : EReal)})

/-- A separate coordinate for each possible draw, even when never used. -/
abbrev Index := ℕ × ℤ × ℕ × Bool
abbrev Tape := Index → ℤ
abbrev Population := List ℤ

def gaussianJumpIndex (dx : ℝ) (z : ℝ) : ℤ :=
  ⌊z / dx + (1 / 2 : ℝ)⌋

/-- For dx > 0 the preimage of j is the normal cell in (1.2). -/
def migrationLaw (dt dx : ℝ) : Measure ℤ :=
  (gaussianReal 0 (Real.toNNReal dt)).map (gaussianJumpIndex dx)

instance (dt dx : ℝ) : IsProbabilityMeasure (migrationLaw dt dx) := by
  unfold migrationLaw
  exact Measure.isProbabilityMeasure_map (by
    unfold gaussianJumpIndex
    fun_prop)

def factorLaw (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ) (a : Index) : Measure ℤ :=
  if a.2.2.2 then migrationLaw dt dx
  else ((ν (r (ε * (a.1 : ℝ) * dt) (ε * (a.2.1 : ℝ) * dx))).map
    (fun k : ℕ => (k : ℤ))).toMeasure

instance (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ) (a : Index) :
    IsProbabilityMeasure (factorLaw r ν ε dt dx a) := by
  unfold factorLaw
  split <;> infer_instance

def tapeLaw (r : Growth) (ν : OffspringLaw) (ε dt dx : ℝ) : Measure Tape :=
  Measure.infinitePi (factorLaw r ν ε dt dx)

/-- The list records one site per individual. Labels are only used for sampling. -/
def update (K k : ℕ) (ω : Tape) (pop : Population) : Population :=
  (pop.toFinset.toList).flatMap fun i =>
    let births := ((List.range (pop.count i)).map fun a =>
      (ω (k, i, a, false)).toNat).sum
    (List.range (min K births)).map fun a => i + ω (k, i, a, true)

def population (K : ℕ) (ω : Tape) : ℕ → Population
  | 0 => List.replicate K 0
  | k + 1 => update K k ω (population K ω k)

def logDensity (κ dt dx t x : ℝ) (K : ℕ) (ω : Tape) : EReal :=
  let ε := κ / Real.log (K : ℝ)
  let k := ⌊t / (ε * dt)⌋₊
  let i := ⌊x / (ε * dx)⌋
  let count := (population K ω k).count i
  if count = 0 then ⊤
  else ((-ε * Real.log ((count : ℝ) / (K : ℝ))) : EReal)

/-- The strict cutoff and the critical-scale limit in the interpretation above. -/
theorem main :
    ∀ r : Growth, Measurable (Function.uncurry r) → GoodGrowthAt r 0 →
    ∀ κ : ℝ, 0 < κ →
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      let v := cutoffValue r κ t x
      ((κ : EReal) ≤ v → v = ⊤) ∧
      ∀ U ∈ 𝓝 v, ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ dt dx : ℝ, 0 < dt → dt < δ → 0 < dx → dx < δ * dt →
          ∀ ν : OffspringLaw, ValidOffspring ν dt →
          ∃ K₀ : ℕ, ∀ K : ℕ, max 2 K₀ ≤ K →
            tapeLaw r ν (κ / Real.log (K : ℝ)) dt dx
              {ω | logDensity κ dt dx t x K ω ∉ U} < ENNReal.ofReal η := by
  sorry

end

end OMA.S_arxiv_2105_06985

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Countable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Int.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Set
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Use

/-! Only the parts of Mathlib that the proofs use. Loading them takes about half the time and
memory of `import Mathlib`. -/

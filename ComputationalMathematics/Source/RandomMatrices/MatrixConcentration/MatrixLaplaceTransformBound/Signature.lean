import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaDefs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Laplace transform bound for the largest eigenvalue of a random matrix sum

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, centered, independent (`iIndepFun`) and
almost surely bounded in operator norm by a real number `K`. Let `Y = λ_max(∑ᵢ Xᵢ)`. Then `Y` is
almost everywhere measurable, and for all `t ≥ 0` and `θ ≥ 0`, with `A = {Y ≥ t}` and
`B = {exp(θ t) ≤ exp(θ Y)}`: both events are null-measurable, `exp(θ Y)` is integrable, and
`μ A ≤ μ B ≤ exp(-θ t) ∫⁻ exp(θ Y) dμ` in `ℝ≥0∞`; if `θ > 0` then `A = B`.

Probabilities are measures of events, the exponential moment is a lower Lebesgue integral, the
centering uses entrywise Lebesgue expectations (`coordinateExpectation`), and the operator norm
is the coordinate formula `realMatrixCoordinateOperatorNorm`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixLaplaceTransformBound
open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation

/-- The Laplace transform (Markov) bound `μ {λ_max(S) ≥ t} ≤ exp(-θ t) ∫⁻ exp(θ λ_max(S)) dμ`
for a sum `S` of bounded, centered, independent symmetric random matrices, with probabilities
as measures of events. -/
def Statement : Prop :=
  ∀ n N : ℕ, 0 < n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) →
      (∀ i, coordinateExpectation μ (X i) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
      iIndepFun X μ →
        let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
        let Y : Ω → ℝ := fun ω => largestEigenvalue (S ω)
        AEMeasurable Y μ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, 0 ≤ θ →
          let a : Ω → ℝ := fun ω => Real.exp (θ * Y ω)
          let A : Set Ω := {ω | t ≤ Y ω}
          let B : Set Ω := {ω | Real.exp (θ * t) ≤ a ω}
          NullMeasurableSet A μ ∧ NullMeasurableSet B μ ∧
          Integrable a μ ∧
          let moment := ∫⁻ ω, ENNReal.ofReal (a ω) ∂μ
          μ A ≤ μ B ∧
          μ B ≤ ENNReal.ofReal (Real.exp (-θ * t)) * moment ∧
          μ A ≤ ENNReal.ofReal (Real.exp (-θ * t)) * moment ∧
          (0 < θ → A = B ∧ μ A = μ B)

end NumStability.HDP.Contract.MatrixLaplaceTransformBound

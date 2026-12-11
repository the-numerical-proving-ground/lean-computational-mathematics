import ComputationalMathematics.Analysis.InnerProductSpace.RealInstanceCoherence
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
# Laplace transform bound for the largest eigenvalue, coordinate operator norm

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, centered, independent (`iIndepFun`) and
almost surely bounded in operator norm by a real number `K`. Let `Y = λ_max(∑ᵢ Xᵢ)`. Then `Y` is
almost everywhere measurable, and for all `t ≥ 0` and `θ ≥ 0`, with `A = {Y ≥ t}` and
`B = {exp(θ t) ≤ exp(θ Y)}`: both events are null-measurable, `exp(θ Y)` is integrable,
`ℙ(A) ≤ ℙ(B) ≤ exp(-θ t) 𝔼 exp(θ Y)`, and if `θ > 0` then `A = B`.

Expectations are Bochner integrals, probabilities are real-valued, and the operator norm is
the coordinate formula `realMatrixCoordinateOperatorNorm`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm
open NumStability.HDP.Matrix.RealSpectral

/-- The Laplace transform (Markov) bound `ℙ(λ_max(S) ≥ t) ≤ exp(-θ t) 𝔼 exp(θ λ_max(S))` for
a sum `S` of bounded, centered, independent symmetric random matrices, with the coordinate
operator norm. -/
def Statement : Prop :=
  ∀ n N : ℕ, 0 < n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) →
      (∀ i, (∫ ω, X i ω ∂μ) = 0) →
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
          μ.real A ≤ μ.real B ∧
          μ.real B ≤ Real.exp (-θ * t) * (∫ ω, a ω ∂μ) ∧
          μ.real A ≤ Real.exp (-θ * t) * (∫ ω, a ω ∂μ) ∧
          (0 < θ → A = B ∧ μ.real A = μ.real B)

end NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm

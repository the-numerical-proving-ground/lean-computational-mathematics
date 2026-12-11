import ComputationalMathematics.Analysis.MatrixExponentialSeries
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrixAction
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Reduction of the largest-eigenvalue MGF to a trace

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, centered, independent (`iIndepFun`) and
almost surely bounded in operator norm by a real number `K`. Let `θ ≥ 0` (including `θ = 0`),
`S = ∑ᵢ Xᵢ`, `a = exp(θ λ_max(S))`, `b = λ_max(exp(θ S))` and `c = tr exp(θ S)`. Then `a`, `b`
and `c` are integrable, `a = b ≤ c` almost surely, and `𝔼 a = 𝔼 b ≤ 𝔼 c`.

For the empty family `S = 0`, so `a = b = 1` and `c = n`. The trace is the ordinary
(unnormalized) trace, expectations are Bochner integrals, the operator norm is the coordinate
formula `realMatrixCoordinateOperatorNorm`, and the exponential is the matrix exponential.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract.TraceMomentGeneratingFunctionReduction
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- The supremum of the real eigenvalues of `A`, that is, of the reals `z` with `A v = z v`
for some nonzero vector `v`. For a symmetric matrix of positive dimension this is its largest
eigenvalue. -/
def largestEigenvalue {n : ℕ} (A : RealMatrix n) : ℝ :=
  sSup {z : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
    ∀ r : Fin n, (∑ s : Fin n, A r s * v s) = z * v r}

/-- The exponential of `A` in the algebra of real `n × n` matrices (not the entrywise
exponential). -/
def matrixExp {n : ℕ} (A : RealMatrix n) : RealMatrix n :=
  letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
  (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp A)

/-- For a sum `S` of bounded, centered, independent symmetric random matrices and `θ ≥ 0`:
`exp(θ λ_max(S)) = λ_max(exp(θ S)) ≤ tr exp(θ S)` almost surely, with all three integrable,
and the corresponding relations between their expectations. -/
def traceMGFReductionStatement : Prop :=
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
      ∀ θ : ℝ, 0 ≤ θ →
        let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
        let a : Ω → ℝ := fun ω => Real.exp (θ * largestEigenvalue (S ω))
        let b : Ω → ℝ := fun ω => largestEigenvalue (matrixExp (θ • S ω))
        let c : Ω → ℝ := fun ω => Matrix.trace (matrixExp (θ • S ω))
        Integrable a μ ∧ Integrable b μ ∧ Integrable c μ ∧
        (∀ᵐ ω ∂μ, a ω = b ω ∧ b ω ≤ c ω) ∧
        (∫ ω, a ω ∂μ) = (∫ ω, b ω ∂μ) ∧
        (∫ ω, b ω ∂μ) ≤ (∫ ω, c ω ∂μ)

end NumStability.HDP.Contract.TraceMomentGeneratingFunctionReduction

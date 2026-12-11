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
# Matrix log-MGF bound with the coordinate operator norm

Let `n ≥ 1`, `N ≥ 1`, and let `X₁, …, X_N` be measurable random real `n × n` matrices that are
almost surely symmetric, centered, independent (`iIndepFun`) and almost surely bounded in
operator norm by a real number `K`. Let `θ ≥ 0`, `S = ∑ᵢ Xᵢ` and `Mᵢ = 𝔼 exp(θ Xᵢ)`. Then
`exp(θ Xᵢ)` and `exp(θ λ_max(S))` are integrable, every `Mᵢ` is positive semidefinite and
invertible, spectral logarithms `Lᵢ = log Mᵢ` exist, and for every choice of them
`𝔼 exp(θ λ_max(S)) ≤ tr exp(∑ᵢ Lᵢ)`.

Expectations are Bochner integrals, the operator norm is the coordinate formula
`realMatrixCoordinateOperatorNorm`, and the exponential is the matrix exponential.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm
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

/-- The matrix log-MGF bound `𝔼 exp(θ λ_max(S)) ≤ tr exp(∑ᵢ log 𝔼 exp(θ Xᵢ))` for a nonempty
family of bounded, centered, independent symmetric random matrices, with Bochner expectations
and the coordinate operator norm. -/
def matrixLogMGFStatement : Prop :=
  ∀ n N : ℕ, 0 < n → 0 < N →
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
        let M : Fin N → RealMatrix n := fun i => ∫ ω, matrixExp (θ • X i ω) ∂μ
        (∀ i, Integrable (fun ω => matrixExp (θ • X i ω)) μ) ∧
        (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
        Integrable (fun ω => Real.exp (θ * largestEigenvalue (S ω))) μ ∧
        (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
        (∀ L : Fin N → RealMatrix n,
          (∀ i, RawSpectralImage (M i) Real.log (L i)) →
          (∫ ω, Real.exp (θ * largestEigenvalue (S ω)) ∂μ) ≤
            Matrix.trace (matrixExp (∑ i, L i)))

end NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm

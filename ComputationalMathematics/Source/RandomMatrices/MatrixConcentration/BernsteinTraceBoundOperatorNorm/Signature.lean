import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix Bernstein trace bound with the Euclidean operator norm

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, centered, independent (`iIndepFun`) and
almost surely bounded in operator norm by `K > 0`. Let `0 ≤ θ < 3 / K`, `S = ∑ᵢ Xᵢ`,
`Mᵢ = 𝔼 exp(θ Xᵢ)`, `Z = ∑ᵢ 𝔼 Xᵢ²` and `g = (θ² / 2) / (1 - θ K / 3)`. Then the moments
involved are integrable, `Z` is positive semidefinite with `λ_max(Z) = ‖Z‖`, every `Mᵢ` is
positive semidefinite and invertible with a spectral logarithm `Lᵢ`, and for every choice of
the `Lᵢ`
`𝔼 exp(θ λ_max(S)) ≤ tr exp(∑ᵢ Lᵢ) ≤ tr exp(g Z) ≤ n λ_max(exp(g Z)) = n exp(g λ_max(Z))
= n exp(g ‖Z‖)`.

Expectations are Bochner integrals, the norm is `realMatrixOperatorNorm`, the operator norm
of the matrix acting on Euclidean space, and the matrix exponential is the exponential in the
normed algebra of matrices.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract.BernsteinTraceBoundOperatorNorm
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

/-- The matrix Bernstein trace chain for bounded, centered, independent symmetric random
matrices, with the Euclidean operator norm. -/
def bernsteinTraceBoundStatement : Prop :=
  ∀ n N : ℕ, 0 < n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) →
      (∀ i, (∫ ω, X i ω ∂μ) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K) →
      iIndepFun X μ →
      0 < K → ∀ θ : ℝ, 0 ≤ θ → θ < 3 / K →
        let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
        let M : Fin N → RealMatrix n := fun i => ∫ ω, matrixExp (θ • X i ω) ∂μ
        let Z : RealMatrix n := ∑ i, ∫ ω, (X i ω)^2 ∂μ
        let g : ℝ := (θ^2/2) / (1 - |θ| * K / 3)
        let E : ℝ := ∫ ω, Real.exp (θ * largestEigenvalue (S ω)) ∂μ
        (∀ i, Integrable (fun ω => (X i ω)^2) μ) ∧
        (∀ i, Integrable (fun ω => matrixExp (θ • X i ω)) μ) ∧
        Integrable (fun ω => Real.exp (θ * largestEigenvalue (S ω))) μ ∧
        RawPSD Z ∧ largestEigenvalue Z = NumStability.realMatrixOperatorNorm Z ∧
        (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
        (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
        (∀ L : Fin N → RealMatrix n,
          (∀ i, RawSpectralImage (M i) Real.log (L i)) →
          E ≤ Matrix.trace (matrixExp (∑ i, L i)) ∧
          Matrix.trace (matrixExp (∑ i, L i)) ≤ Matrix.trace (matrixExp (g • Z)) ∧
          Matrix.trace (matrixExp (g • Z)) ≤ (n:ℝ)*largestEigenvalue (matrixExp (g • Z)) ∧
          (n:ℝ)*largestEigenvalue (matrixExp (g • Z)) = (n:ℝ)*Real.exp (g*largestEigenvalue Z) ∧
          (n:ℝ)*Real.exp (g*largestEigenvalue Z) =
            (n:ℝ)*Real.exp (g*NumStability.realMatrixOperatorNorm Z) ∧
          E ≤ (n:ℝ)*Real.exp (g*NumStability.realMatrixOperatorNorm Z))

end NumStability.HDP.Contract.BernsteinTraceBoundOperatorNorm

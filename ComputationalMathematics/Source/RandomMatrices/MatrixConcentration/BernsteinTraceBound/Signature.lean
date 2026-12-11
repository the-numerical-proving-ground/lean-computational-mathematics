import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.BernsteinTraceBoundOperatorNorm.Signature
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula

/-!
# Matrix Bernstein trace bound

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, centered, independent (`iIndepFun`) and
almost surely bounded in operator norm by `K > 0`. Let `0 ≤ θ < 3 / K`, `S = ∑ᵢ Xᵢ`,
`Mᵢ = 𝔼 exp(θ Xᵢ)`, `Z = ∑ᵢ 𝔼 Xᵢ²` and `g = (θ² / 2) / (1 - θ K / 3)`. Then `Xᵢ²`,
`exp(θ Xᵢ)` and `exp(θ λ_max(S))` are integrable, `Z` is positive semidefinite with
`λ_max(Z) = ‖Z‖`, every `Mᵢ` is positive semidefinite and invertible, spectral logarithms
`Lᵢ = log Mᵢ` exist, and for every choice of them
`𝔼 exp(θ λ_max(S)) ≤ tr exp(∑ᵢ Lᵢ) ≤ tr exp(g Z) ≤ n λ_max(exp(g Z)) = n exp(g λ_max(Z))
= n exp(g ‖Z‖)`.

Expectations are Bochner integrals and the operator norm is the coordinate formula
`realMatrixCoordinateOperatorNorm`, the supremum of `‖A x‖` over Euclidean unit vectors `x`.
The largest eigenvalue and the matrix exponential are `largestEigenvalue` and `matrixExp`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace NumStability.HDP.Contract.BernsteinTraceBound

open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open BernsteinTraceBoundOperatorNorm (largestEigenvalue matrixExp)
open scoped BigOperators Matrix.Norms.Elementwise

/-- The matrix Bernstein trace chain for bounded, centered, independent symmetric random
matrices, with the operator norm given by the coordinate formula. -/
def bernsteinTraceBoundStatement : Prop :=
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
      0 < K → ∀ θ : ℝ, 0 ≤ θ → θ < 3 / K →
        let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
        let M : Fin N → RealMatrix n := fun i => ∫ ω, matrixExp (θ • X i ω) ∂μ
        let Z : RealMatrix n := ∑ i, ∫ ω, (X i ω)^2 ∂μ
        let g : ℝ := (θ^2/2) / (1 - |θ| * K / 3)
        let E : ℝ := ∫ ω, Real.exp (θ * largestEigenvalue (S ω)) ∂μ
        (∀ i, Integrable (fun ω => (X i ω)^2) μ) ∧
        (∀ i, Integrable (fun ω => matrixExp (θ • X i ω)) μ) ∧
        Integrable (fun ω => Real.exp (θ * largestEigenvalue (S ω))) μ ∧
        RawPSD Z ∧ largestEigenvalue Z = NumStability.realMatrixCoordinateOperatorNorm Z ∧
        (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
        (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
        (∀ L : Fin N → RealMatrix n,
          (∀ i, RawSpectralImage (M i) Real.log (L i)) →
          E ≤ Matrix.trace (matrixExp (∑ i, L i)) ∧
          Matrix.trace (matrixExp (∑ i, L i)) ≤ Matrix.trace (matrixExp (g • Z)) ∧
          Matrix.trace (matrixExp (g • Z)) ≤ (n:ℝ)*largestEigenvalue (matrixExp (g • Z)) ∧
          (n:ℝ)*largestEigenvalue (matrixExp (g • Z)) = (n:ℝ)*Real.exp (g*largestEigenvalue Z) ∧
          (n:ℝ)*Real.exp (g*largestEigenvalue Z) =
            (n:ℝ)*Real.exp (g*NumStability.realMatrixCoordinateOperatorNorm Z) ∧
          E ≤ (n:ℝ)*Real.exp (g*NumStability.realMatrixCoordinateOperatorNorm Z))


end NumStability.HDP.Contract.BernsteinTraceBound

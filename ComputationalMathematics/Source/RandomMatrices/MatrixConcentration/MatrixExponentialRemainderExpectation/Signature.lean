import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Deterministic and expected quadratic bounds for the matrix exponential

Two statements are combined. The deterministic one: for `K > 0`, `|θ| < 3 / K` and a real
symmetric matrix `X` with `‖X‖ ≤ K`, a spectral image `E = exp(θ X)` exists and every such `E`
satisfies `E ≤ I + θ X + g X²` in the positive semidefinite order, with
`g = (θ² / 2) / (1 - |θ| K / 3)`. The expected one: for a measurable, almost surely symmetric,
centered random matrix `X` with `‖X‖ ≤ K` almost surely, `K > 0` and `|θ| < 3 / K`, the
matrices `X`, `X²` and `exp(θ X)` are integrable and `𝔼 exp(θ X) ≤ I + g 𝔼 X²` in the positive
semidefinite order.

The norm is the Euclidean operator norm, the exponential is the matrix exponential, and
expectations are Bochner integrals in the space of matrices.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.Elementwise


/-- The quadratic upper bound `exp(θ X) ≤ I + θ X + g X²` for a symmetric matrix `X` with
`‖X‖ ≤ K` and `|θ| < 3 / K`. -/
def matrixExponentialDeterministicBoundStatement : Prop :=
  ∀ (n : ℕ) (K : ℝ), 0 < K → ∀ theta : ℝ, |theta| < 3 / K →
    ∀ X : RealMatrix n, RawSymmetric X →
      NumStability.realMatrixOperatorNorm X ≤ K →
      (∃ E : RealMatrix n, RawSpectralImage X (fun x => Real.exp (theta * x)) E) ∧
      ∀ E : RealMatrix n, RawSpectralImage X (fun x => Real.exp (theta * x)) E →
        RawPSD (((1 : RealMatrix n) + theta • X +
          ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) • X ^ 2) - E)

/-- For a bounded, centered, symmetric random matrix, `𝔼 exp(θ X) ≤ I + g 𝔼 X²` in the positive
semidefinite order, together with the integrability of `X`, `X²` and `exp(θ X)`. -/
def matrixExponentialExpectedBoundStatement : Prop :=
  ∀ n : ℕ,
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → RealMatrix n) (K : ℝ),
      Measurable X →
      (∀ᵐ ω ∂μ, RawSymmetric (X ω)) →
      (∫ ω, X ω ∂μ) = 0 →
      0 < K →
      (∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X ω) ≤ K) →
      ∀ θ : ℝ, |θ| < 3 / K →
        let g := (θ ^ 2 / 2) / (1 - |θ| * K / 3)
        Integrable X μ ∧
          Integrable (fun ω => (X ω) ^ 2) μ ∧
          Integrable (fun ω => (show Matrix (Fin n) (Fin n) ℝ from
            NormedSpace.exp (θ • X ω))) μ ∧
          RawPSD (((1 : RealMatrix n) + g • (∫ ω, (X ω) ^ 2 ∂μ)) -
            (∫ ω, (show Matrix (Fin n) (Fin n) ℝ from
              NormedSpace.exp (θ • X ω)) ∂μ))


/-- The deterministic and the expected quadratic bounds for the matrix exponential. -/
def matrixExponentialRemainderExpectationStatement : Prop :=
  matrixExponentialDeterministicBoundStatement ∧
    matrixExponentialExpectedBoundStatement.{u}

end NumStability.HDP.Contract

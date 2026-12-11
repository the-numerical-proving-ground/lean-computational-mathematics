import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Moment generating function bound for a bounded random matrix

Let `X` be a measurable, almost surely symmetric, centered random real `n × n` matrix with
`‖X‖ ≤ K` almost surely in the Euclidean operator norm, where `K > 0`, and let `θ` be real with
`|θ| < 3 / K` (both signs allowed). With `g = (θ² / 2) / (1 - |θ| K / 3)`, the matrices `X²` and
`exp(θ X)` are integrable and `𝔼 exp(θ X) ≤ exp(g 𝔼 X²)` in the positive semidefinite order.

The exponential is the matrix exponential and expectations are Bochner integrals in the space
of matrices.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.Elementwise

/-- The bound `𝔼 exp(θ X) ≤ exp(g 𝔼 X²)`, `g = (θ² / 2) / (1 - |θ| K / 3)`, for a bounded,
centered, symmetric random matrix `X` and `|θ| < 3 / K`. -/
def matrixMGFBoundStatement : Prop :=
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
        Integrable (fun ω => (X ω) ^ 2) μ ∧
          Integrable (fun ω => NormedSpace.exp (θ • X ω)) μ ∧
            RawPSD (NormedSpace.exp (g • (∫ ω, (X ω) ^ 2 ∂μ)) -
              (∫ ω, NormedSpace.exp (θ • X ω) ∂μ))

end NumStability.HDP.Contract

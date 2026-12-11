import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Trace bounds for the centered covariance increment

Let `X` be a random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment such that
`‖X‖ ≤ K √(E‖X‖²)` almost surely for some `K ≥ 1`. Put `A = X Xᵀ`, `Σ = E A` and
`M = 2 K² tr Σ`. Then `A` is integrable, `Σ` is positive semidefinite with `tr Σ = E‖X‖²`,
`‖Σ‖ ≤ tr Σ ≤ n ‖Σ‖` and `K² tr Σ + ‖Σ‖ ≤ M`; almost surely
`‖A - Σ‖ ≤ ‖X‖² + ‖Σ‖ ≤ K² tr Σ + ‖Σ‖` and `‖A - Σ‖ ≤ M`. The bound `‖Xᵢ Xᵢᵀ - Σ‖ ≤ M` also holds
almost surely for every member of a family of `m ≥ 1` independent copies of `X` on any
probability space. Matrix norms are Euclidean operator norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- Population and sample bounds `‖X Xᵀ - Σ‖ ≤ 2 K² tr Σ`, with the trace and operator-norm
comparisons for the second-moment matrix `Σ`. -/
def covarianceIncrementTraceBoundStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
    ∀ K : ℝ, 1 ≤ K →
      (∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) →
      let A : Ω → RealMatrix n := fun ω => Matrix.vecMulVec (X ω) (X ω)
      let Sigma : RealMatrix n := ∫ ω, A ω ∂P
      let M : ℝ := 2 * K ^ 2 * Matrix.trace Sigma
      Integrable A P ∧ RawPSD Sigma ∧
        Matrix.trace Sigma = (∫ ω, ‖X ω‖ ^ 2 ∂P) ∧
        NumStability.realMatrixOperatorNorm Sigma ≤ Matrix.trace Sigma ∧
        Matrix.trace Sigma ≤ (n : ℝ) * NumStability.realMatrixOperatorNorm Sigma ∧
        (K ^ 2 * Matrix.trace Sigma + NumStability.realMatrixOperatorNorm Sigma ≤ M) ∧
        (∀ᵐ ω ∂P,
          (NumStability.realMatrixOperatorNorm (A ω - Sigma) ≤
            ‖X ω‖ ^ 2 + NumStability.realMatrixOperatorNorm Sigma) ∧
          (‖X ω‖ ^ 2 + NumStability.realMatrixOperatorNorm Sigma ≤
            K ^ 2 * Matrix.trace Sigma + NumStability.realMatrixOperatorNorm Sigma) ∧
          NumStability.realMatrixOperatorNorm (A ω - Sigma) ≤ M) ∧
        ∀ m : ℕ, 0 < m →
        ∀ (Ωs : Type v) [MeasurableSpace Ωs] (Q : Measure Ωs) [IsProbabilityMeasure Q]
          (Xi : Fin m → Ωs → EuclideanSpace ℝ (Fin n)),
          (∀ i, Measurable (Xi i)) → iIndepFun Xi Q →
          (∀ i, IdentDistrib (Xi i) X Q P) →
          ∀ i, ∀ᵐ ω ∂Q, NumStability.realMatrixOperatorNorm
            (Matrix.vecMulVec (Xi i ω) (Xi i ω) - Sigma) ≤ M

end NumStability.HDP.Contract

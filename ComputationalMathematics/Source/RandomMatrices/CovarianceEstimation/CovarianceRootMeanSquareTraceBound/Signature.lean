import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Trace form of the root-mean-square boundedness condition

Let `X` be a random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment such that
`‖X‖ ≤ K √(E‖X‖²)` almost surely for some `K ≥ 1`. Then the rank-one matrix `X Xᵀ` is
integrable, its expectation `Σ` satisfies `tr Σ = E‖X‖²`, and `‖X‖² ≤ K² tr Σ` almost surely. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- The root-mean-square bound on `‖X‖` in the form `‖X‖² ≤ K² tr Σ`, together with
`tr Σ = E‖X‖²` for `Σ = E[X Xᵀ]`. -/
def covarianceRootMeanSquareTraceBoundStatement : Prop :=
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
      Integrable A P ∧
        Matrix.trace Sigma = (∫ ω, ‖X ω‖ ^ 2 ∂P) ∧
        (∀ᵐ ω ∂P, ‖X ω‖ ^ 2 ≤ K ^ 2 * Matrix.trace Sigma)

end NumStability.HDP.Contract

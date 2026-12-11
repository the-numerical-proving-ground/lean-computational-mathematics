import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Square of a rank-one matrix and its order bound

Let `X` be a random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment such that
`‖X‖ ≤ K √(E‖X‖²)` almost surely for some `K ≥ 1`. Put `A = X Xᵀ` and `Σ = E A`. Then `A` is
integrable, `tr Σ = E‖X‖²`, `A² = ‖X‖² A` at every outcome, and almost surely
`‖X‖² A ≼ (K² tr Σ) A` and `A² ≼ (K² tr Σ) A` in the positive semidefinite order. Squares are
taken in the real matrix ring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- The identity `(X Xᵀ)² = ‖X‖² X Xᵀ` and the almost-sure bound `(X Xᵀ)² ≼ (K² tr Σ) X Xᵀ`,
with `tr Σ = E‖X‖²`. -/
def rankOneSquareOrderStatement : Prop :=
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
        (∀ ω, (A ω) ^ 2 = ‖X ω‖ ^ 2 • A ω) ∧
        (∀ᵐ ω ∂P, RawLE (‖X ω‖ ^ 2 • A ω)
          ((K ^ 2 * Matrix.trace Sigma) • A ω)) ∧
        (∀ᵐ ω ∂P, RawLE ((A ω) ^ 2)
          ((K ^ 2 * Matrix.trace Sigma) • A ω))

end NumStability.HDP.Contract

import ComputationalMathematics.HDP.Vector.Covariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace of the second-moment matrix

Let `X = (X₁, …, Xₙ)` be measurable real random variables on a probability space with
`E Xᵢ² < ∞` for every `i`. Then every product `Xᵢ Xⱼ` is integrable, `‖X‖²` is integrable for the
Euclidean norm, and `E ‖X‖² = tr E[X Xᵀ]`, where `E[X Xᵀ]` is the entrywise second-moment matrix.
All finite dimensions, including `n = 0`, are covered. -/
noncomputable section
universe u
namespace NumStability.HDP.Contract
open MeasureTheory

/-- Finite coordinate second moments give integrable entries `Xᵢ Xⱼ` and the identity
`E ‖X‖² = tr E[X Xᵀ]`. -/
def traceSecondMomentStatement : Prop :=
  ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) →
      (∀ i j, Integrable (fun ω => X i ω * X j ω) μ) ∧
      Integrable (fun ω =>
        ‖(WithLp.toLp 2 (fun i => X i ω) : EuclideanSpace ℝ (Fin n))‖ ^ 2) μ ∧
      (∫ ω, ‖(WithLp.toLp 2 (fun i => X i ω) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂μ) =
        Matrix.trace (NumStability.HDP.Vector.Covariance.secondMomentMatrix μ X)

end NumStability.HDP.Contract

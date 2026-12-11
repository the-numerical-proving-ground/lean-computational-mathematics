import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Second moment of the centered rank-one matrix

Let `X` be a random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment such that
`‖X‖ ≤ K √(E‖X‖²)` almost surely for some `K ≥ 1`. Put `A = X Xᵀ`, `Σ = E A`, `B = E A²` and
`V = E (A - Σ)²`. Then `A`, `A²` and `(A - Σ)²` are integrable, `V = B - Σ²`, and both
`B - Σ² ≼ B` and `V ≼ B` hold in the positive semidefinite order. Products and squares are
taken in the real matrix ring; expectations are Bochner integrals over real `n × n` matrices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- The identity `E (A - Σ)² = E A² - Σ²` for `A = X Xᵀ` and `Σ = E A`, the positive
semidefinite comparisons with `E A²`, and the integrability they require. -/
def covarianceCenteredSquareStatement : Prop :=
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
      let B : RealMatrix n := ∫ ω, (A ω) ^ 2 ∂P
      let V : RealMatrix n := ∫ ω, (A ω - Sigma) ^ 2 ∂P
      Integrable A P ∧
        Integrable (fun ω => (A ω) ^ 2) P ∧
        Integrable (fun ω => (A ω - Sigma) ^ 2) P ∧
        V = B - Sigma ^ 2 ∧
        RawLE (B - Sigma ^ 2) B ∧
        RawLE V B

end NumStability.HDP.Contract

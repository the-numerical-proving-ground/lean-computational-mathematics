import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Matrix variance bound for covariance estimation

Let `X` be a random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment such that
`‖X‖ ≤ K √(E‖X‖²)` almost surely for some `K ≥ 1`. Put `A = X Xᵀ`, `Σ = E A`, `B = E A²` and
`V = E (A - Σ)²`. Then `A`, `A²` and `(A - Σ)²` are integrable, `B ≼ (K² tr Σ) Σ` in the positive
semidefinite order, and `‖V‖ ≤ K² tr Σ ‖Σ‖`. For `m ≥ 1` independent copies `Xᵢ` of `X` on any
probability space, the summands `Zᵢ = Xᵢ Xᵢᵀ - Σ` have integrable squares, and the matrix
variance `σ² = ‖∑ᵢ E Zᵢ²‖` equals `m ‖V‖` and is at most `K² m tr Σ ‖Σ‖`. Products and squares
are taken in the real matrix ring; matrix norms are Euclidean operator norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- The bound `E (X Xᵀ)² ≼ (K² tr Σ) Σ` and the resulting bound on the matrix variance of `m`
independent centered summands `Xᵢ Xᵢᵀ - Σ`. -/
def covarianceVarianceProxyStatement : Prop :=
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
        RawLE B ((K ^ 2 * Matrix.trace Sigma) • Sigma) ∧
        (NumStability.realMatrixOperatorNorm V ≤
          K ^ 2 * Matrix.trace Sigma * NumStability.realMatrixOperatorNorm Sigma) ∧
        ∀ m : ℕ, 0 < m →
        ∀ (Ωs : Type v) [MeasurableSpace Ωs] (Q : Measure Ωs) [IsProbabilityMeasure Q]
          (Xi : Fin m → Ωs → EuclideanSpace ℝ (Fin n)),
          (∀ i, Measurable (Xi i)) → iIndepFun Xi Q →
          (∀ i, IdentDistrib (Xi i) X Q P) →
          let Z : Fin m → Ωs → RealMatrix n := fun i ω =>
            Matrix.vecMulVec (Xi i ω) (Xi i ω) - Sigma
          let sigma2 : ℝ := NumStability.realMatrixOperatorNorm
            (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂Q)
          (∀ i, Integrable (fun ω => (Z i ω) ^ 2) Q) ∧
            sigma2 = (m : ℝ) * NumStability.realMatrixOperatorNorm V ∧
            sigma2 ≤ K ^ 2 * (m : ℝ) * Matrix.trace Sigma *
              NumStability.realMatrixOperatorNorm Sigma

end NumStability.HDP.Contract

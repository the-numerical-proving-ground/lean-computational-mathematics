import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Vector.Covariance
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General covariance estimation for bounded vectors

There is an absolute constant `C > 0` with the following property. Let `X` be a random vector
in `ℝⁿ` (`n ≥ 2`) with finite second moment such that `‖X‖ ≤ K √(E‖X‖²)` almost surely for some
`K ≥ 1`, and let `Σ = E[X Xᵀ]`. For `m ≥ 1` independent copies of `X`, the operator-norm error
of the sample second-moment matrix `Σₘ = m⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` is integrable and
`E ‖Σₘ - Σ‖ ≤ C (√(K² n log n / m) + K² n log n / m) ‖Σ‖`.
The population and sample probability spaces may differ; the samples are independent copies
of `X` as whole vectors, and the mean of `X` is arbitrary.
-/
noncomputable section
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Expected Euclidean operator-norm error of the uncentered sample second-moment matrix,
bounded by an absolute constant times `(√(K² n log n / m) + K² n log n / m) ‖Σ‖`. -/
def generalCovarianceEstimationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
    ∀ K : ℝ, 1 ≤ K →
      (∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) →
    ∀ m : ℕ, 0 < m →
    ∀ (Ωs : Type v) [MeasurableSpace Ωs] (Q : Measure Ωs) [IsProbabilityMeasure Q]
      (Xi : Fin m → Ωs → EuclideanSpace ℝ (Fin n)),
      (∀ i, Measurable (Xi i)) →
      iIndepFun Xi Q →
      (∀ i, IdentDistrib (Xi i) X Q P) →
      let Sigma : Matrix (Fin n) (Fin n) ℝ :=
        NumStability.HDP.Vector.Covariance.secondMomentMatrix P (fun j ω => X ω j)
      let error : Ωs → ℝ := fun ω =>
        NumStability.realMatrixOperatorNorm
          ((m : ℝ)⁻¹ • (∑ i : Fin m, Matrix.vecMulVec (Xi i ω) (Xi i ω)) - Sigma)
      Integrable error Q ∧
        (∫ ω, error ω ∂Q) ≤
          C * (Real.sqrt (K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) +
            K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) *
            NumStability.realMatrixOperatorNorm Sigma

end NumStability.HDP.Contract

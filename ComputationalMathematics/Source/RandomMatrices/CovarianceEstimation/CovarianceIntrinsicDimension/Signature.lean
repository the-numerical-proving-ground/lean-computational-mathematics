import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Covariance estimation in terms of the intrinsic dimension

There are absolute constants `C, D > 0` with the following property. Let `X` be a random vector
in `ℝⁿ` (`n ≥ 2`) with finite second moment such that `‖X‖ ≤ K √(E‖X‖²)` almost surely for some
`K ≥ 1`, let `Σ = E[X Xᵀ]`, and let `r = tr Σ / ‖Σ‖` be its intrinsic dimension, with `r = 0`
when `Σ = 0`. For `m ≥ 1` independent copies of `X` on any probability space, the operator-norm
error `‖Σₘ - Σ‖` of the sample second-moment matrix `Σₘ = m⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` is integrable,
`0 ≤ r ≤ n`, and
`E ‖Σₘ - Σ‖ ≤ C (√(K² r log n / m) + K² r log n / m) ‖Σ‖`,
which is at most the same expression with `r` replaced by `n`. Moreover, if `0 < ε < 1` and
`m ≥ D K² r log n / ε²`, then `E ‖Σₘ - Σ‖ ≤ ε ‖Σ‖`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract.CovarianceIntrinsicDimension
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise Classical

/-- Expected covariance error in terms of the intrinsic dimension `r = tr Σ / ‖Σ‖`, its
comparison with the ambient-dimension rate, and the resulting sufficient sample size. -/
def covarianceIntrinsicDimensionStatement : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ n : ℕ, 2 ≤ n →
      letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
      letI : MeasurableSpace (RealMatrix n) := borel _
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin n)),
        Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
      ∀ K : ℝ, 1 ≤ K →
        (∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) →
      ∀ m : ℕ, 0 < m →
      ∀ (Ωs : Type v) [MeasurableSpace Ωs] (Q : Measure Ωs) [IsProbabilityMeasure Q]
        (Xi : Fin m → Ωs → EuclideanSpace ℝ (Fin n)),
        (∀ i, Measurable (Xi i)) → iIndepFun Xi Q →
        (∀ i, IdentDistrib (Xi i) X Q P) →
        let Sigma : RealMatrix n := ∫ ω, Matrix.vecMulVec (X ω) (X ω) ∂P
        let r : ℝ := if Sigma = 0 then 0
          else Matrix.trace Sigma / NumStability.realMatrixOperatorNorm Sigma
        let error : Ωs → ℝ := fun ω => NumStability.realMatrixOperatorNorm
          ((m : ℝ)⁻¹ • (∑ i : Fin m, Matrix.vecMulVec (Xi i ω) (Xi i ω)) - Sigma)
        let intrinsic : ℝ :=
          (Real.sqrt (K ^ 2 * r * Real.log (n : ℝ) / (m : ℝ)) +
            K ^ 2 * r * Real.log (n : ℝ) / (m : ℝ)) *
              NumStability.realMatrixOperatorNorm Sigma
        let ambient : ℝ :=
          (Real.sqrt (K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) +
            K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)) *
              NumStability.realMatrixOperatorNorm Sigma
        Integrable (fun ω => Matrix.vecMulVec (X ω) (X ω)) P ∧
          Integrable error Q ∧ 0 ≤ r ∧ r ≤ (n : ℝ) ∧
          (∫ ω, error ω ∂Q) ≤ C * intrinsic ∧ C * intrinsic ≤ C * ambient ∧
          ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
            D * K ^ 2 * r * Real.log (n : ℝ) / epsilon ^ 2 ≤ (m : ℝ) →
              (∫ ω, error ω ∂Q) ≤ epsilon * NumStability.realMatrixOperatorNorm Sigma


end NumStability.HDP.Contract.CovarianceIntrinsicDimension

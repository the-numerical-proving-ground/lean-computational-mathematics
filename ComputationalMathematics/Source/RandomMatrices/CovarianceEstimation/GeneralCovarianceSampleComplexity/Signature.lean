import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Vector.Covariance
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A uniform sufficient sample size for covariance estimation

There is one absolute constant `D > 0`, chosen before the dimension, the accuracy, the law of
the vector and the sample, with the following property. Let `X` be a random vector in `ℝⁿ`
(`n ≥ 2`) with finite second moment such that `‖X‖ ≤ K √(E‖X‖²)` almost surely for some
`K ≥ 1`, and let `Σ = E[X Xᵀ]`. If `0 < ε < 1` and `m ≥ D K² n log n / ε²`, then for `m`
independent copies of `X` the operator-norm error `‖Σₘ - Σ‖` of the sample second-moment matrix
`Σₘ = m⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` is integrable and `E ‖Σₘ - Σ‖ ≤ ε ‖Σ‖`.

The population and sample probability spaces may differ; the samples are independent as whole
vectors and each has the law of `X`. Both `Σ` and `Σₘ` are uncentered second-moment matrices;
neither zero mean nor `Σ ≠ 0` is assumed.
-/

noncomputable section
universe u v
namespace NumStability.HDP.Contract.GeneralCovarianceSampleComplexity
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- One absolute constant `D` such that every sample size `m ≥ D K² n log n / ε²` gives
expected relative operator-norm error at most `ε`. -/
def Statement : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, 2 ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
    ∀ K : ℝ, 1 ≤ K →
      (∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) →
    ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
    ∀ m : ℕ, 0 < m →
      D * K ^ 2 * (n : ℝ) * Real.log (n : ℝ) / epsilon ^ 2 ≤ (m : ℝ) →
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
        (∫ ω, error ω ∂Q) ≤ epsilon * NumStability.realMatrixOperatorNorm Sigma

end NumStability.HDP.Contract.GeneralCovarianceSampleComplexity
end

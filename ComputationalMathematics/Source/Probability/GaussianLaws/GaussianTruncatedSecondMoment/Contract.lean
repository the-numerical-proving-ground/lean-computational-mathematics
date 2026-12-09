import ComputationalMathematics.Source.Probability.GaussianLaws.GaussianTruncatedSecondMoment.Signature
import ComputationalMathematics.HDP.Scalar.GaussianTails

/-! contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems

/-- the exact standard-normal truncated
second-moment identity and its bound obtained. -/
theorem gaussian_truncated_second_moment (t : ℝ) (ht : 1 ≤ t) :
    (∫ x in Ioi t, x ^ 2 ∂standardNormalLaw) =
        t * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) +
          standardNormalLaw.real (Ici t) ∧
      (∫ x in Ioi t, x ^ 2 ∂standardNormalLaw) ≤
        (t + 1 / t) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(t ^ 2) / 2) :=
  NumStability.HDP.Scalar.GaussianTails.standardNormal_truncatedSecondMoment t ht

/-- The implementation inhabits the frozen source-facing signature. -/
theorem gaussian_truncated_second_moment_contract :
    gaussian_truncated_second_moment_contract_type := by
  intro t ht
  exact gaussian_truncated_second_moment t ht

end NumStability.HDP.Contract

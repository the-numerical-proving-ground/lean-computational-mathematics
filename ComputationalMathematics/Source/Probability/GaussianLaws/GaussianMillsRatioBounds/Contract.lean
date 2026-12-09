import ComputationalMathematics.Source.Probability.GaussianLaws.GaussianMillsRatioBounds.Signature
import ComputationalMathematics.HDP.Scalar.GaussianTails

/-! contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems

/-- the two-sided Mills-ratio estimate for
the upper tail of a standard-normal random variable. -/
theorem gaussian_mills_ratio_bounds (t : ℝ) (ht : 0 < t) :
    (Real.sqrt (2 * Real.pi))⁻¹ *
          ((1 / t - 1 / t ^ 3) * Real.exp (-(t ^ 2) / 2)) ≤
        standardNormalLaw.real (Ici t) ∧
      standardNormalLaw.real (Ici t) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ((1 / t) * Real.exp (-(t ^ 2) / 2)) :=
  NumStability.HDP.Scalar.GaussianTails.standardNormalTail_bounds t ht

/-- The implementation inhabits the frozen source-facing signature. -/
theorem gaussian_mills_ratio_bounds_contract :
    gaussian_mills_ratio_bounds_contract_type := by
  intro t ht
  exact gaussian_mills_ratio_bounds t ht

end NumStability.HDP.Contract

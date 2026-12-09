import ComputationalMathematics.Source.Probability.GaussianLaws.GaussianOneSidedTail.Signature
import ComputationalMathematics.HDP.Scalar.GaussianTails

/-! contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems

/-- for `t ≥ 1`, the standard-normal upper
tail is bounded by the standard-normal density at `t`. -/
theorem gaussian_one_sided_tail (t : ℝ) (ht : 1 ≤ t) :
    standardNormalLaw.real (Ici t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) :=
  NumStability.HDP.Scalar.GaussianTails.standardNormalTail_le_density t ht

/-- The implementation inhabits the frozen source-facing signature. -/
theorem gaussian_one_sided_tail_contract : gaussian_one_sided_tail_contract_type := by
  intro t ht
  exact gaussian_one_sided_tail t ht

end NumStability.HDP.Contract

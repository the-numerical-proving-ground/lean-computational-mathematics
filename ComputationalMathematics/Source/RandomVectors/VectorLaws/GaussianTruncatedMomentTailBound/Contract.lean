import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianTruncatedMomentTailBound.Signature
import ComputationalMathematics.HDP.Scalar.GaussianTails

/-! Display: the squared `L²` norm of the tail truncation of a
standard-normal variable has the printed explicit bound, which is below
`4 / R²`. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.GaussianTails

theorem gaussian_truncated_moment_tail_bound : gaussian_truncated_moment_tail_bound_contract_type := by
  intro R hR
  exact ⟨standardNormal_absTail_secondMoment_le R hR,
    standardNormal_absTail_secondMoment_lt_four_div_sq R hR⟩

set_option linter.style.nameCheck false in
theorem gaussian_truncated_moment_tail_bound_contract : gaussian_truncated_moment_tail_bound_contract_type :=
  gaussian_truncated_moment_tail_bound


end NumStability.HDP.Contract

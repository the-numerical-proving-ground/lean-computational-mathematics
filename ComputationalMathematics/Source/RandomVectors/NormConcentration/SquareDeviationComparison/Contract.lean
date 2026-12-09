import ComputationalMathematics.HDP.Scalar.SquareDeviation
import ComputationalMathematics.Source.RandomVectors.NormConcentration.SquareDeviationComparison.Signature

/-! contract for. -/

namespace NumStability.HDP.Contract

/-- squaring a nonnegative scalar preserves at
least the larger of the linear and quadratic deviation scales from one. -/
theorem square_deviation_comparison {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ)
    (h : δ ≤ |z - 1|) : max δ (δ ^ 2) ≤ |z ^ 2 - 1| :=
  NumStability.HDP.Scalar.SquareDeviation.max_le_abs_sq_sub_one hz hδ h

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem square_deviation_comparison_contract : square_deviation_comparison_contract_type := by
  intro z δ hz hδ h
  exact square_deviation_comparison hz hδ h


end NumStability.HDP.Contract

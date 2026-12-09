import ComputationalMathematics.Source.RandomVectors.Geometry.BilinearTruncationError.Signature

/-! Display: expectation of a finite bilinear sum is the corresponding
sum of real `L²` inner products. -/

namespace NumStability.HDP.Contract

theorem bilinear_truncation_error : bilinear_truncation_error_contract_type := by
  intro Ω _ μ m n A U V
  exact NumStability.HDP.Optimization.integral_bilinear_sum_eq_sum_l2_inner A U V

set_option linter.style.nameCheck false in
theorem bilinear_truncation_error_contract : bilinear_truncation_error_contract_type :=
  bilinear_truncation_error


end NumStability.HDP.Contract

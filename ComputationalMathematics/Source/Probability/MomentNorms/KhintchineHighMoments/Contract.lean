import ComputationalMathematics.Source.Probability.MomentNorms.KhintchineHighMoments.Signature
import ComputationalMathematics.HDP.Scalar.Khintchine

/-! Stable wrapper for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Khintchine's inequality for `p ≥ 2`. -/
theorem khintchine_high_moments :
    khintchine_high_moments_contract_type :=
  NumStability.HDP.Scalar.Khintchine.independentSubGaussianKhintchine

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem khintchine_high_moments_contract :
    khintchine_high_moments_contract_type :=
  khintchine_high_moments

end NumStability.HDP.Contract

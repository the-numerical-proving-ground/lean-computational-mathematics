import ComputationalMathematics.Source.Probability.MomentNorms.KhintchineLowMoments.Signature
import ComputationalMathematics.HDP.Scalar.KhintchineLowMoments

/-! Stable wrapper for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Khintchine's inequality for `p = 1`. -/
theorem khintchine_low_moments :
    khintchine_low_moments_contract_type :=
  NumStability.HDP.Scalar.KhintchineLowMoments.independentSubGaussianKhintchineLpOne

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem khintchine_low_moments_contract :
    khintchine_low_moments_contract_type :=
  khintchine_low_moments

end NumStability.HDP.Contract

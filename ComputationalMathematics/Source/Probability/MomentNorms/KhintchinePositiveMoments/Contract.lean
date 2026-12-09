import ComputationalMathematics.Source.Probability.MomentNorms.KhintchinePositiveMoments.Signature
import ComputationalMathematics.HDP.Scalar.KhintchinePositiveMoments

/-! Stable wrapper for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a Khintchine inequality for every `0 < p < 2`. -/
theorem khintchine_positive_moments :
    khintchine_positive_moments_contract_type :=
  NumStability.HDP.Scalar.KhintchinePositiveMoments.independentSubGaussianKhintchinePosLtTwo

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem khintchine_positive_moments_contract :
    khintchine_positive_moments_contract_type :=
  khintchine_positive_moments

end NumStability.HDP.Contract

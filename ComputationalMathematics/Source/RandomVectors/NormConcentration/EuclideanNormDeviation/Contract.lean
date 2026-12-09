import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.NormConcentration.EuclideanNormDeviation.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the Euclidean norm deviates from the
square root of the dimension with a sub-Gaussian tail at coordinate scale
`K²`. -/
theorem euclidean_norm_deviation : euclidean_norm_deviation_contract_type :=
  NumStability.HDP.Vector.NormConcentration.euclideanNormDeviation_tail

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem euclidean_norm_deviation_contract : euclidean_norm_deviation_contract_type :=
  euclidean_norm_deviation


end NumStability.HDP.Contract

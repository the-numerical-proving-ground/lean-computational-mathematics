import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.NormConcentration.SquaredNormDeviation.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the normalized squared Euclidean norm of
a random vector with independent sub-Gaussian coordinates obeys a Bernstein
tail bound at the fourth power of the maximum coordinate `ψ₂` scale. -/
theorem squared_norm_deviation : squared_norm_deviation_contract_type :=
  NumStability.HDP.Vector.NormConcentration.normalizedSquaredEuclideanNorm_tail

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem squared_norm_deviation_contract : squared_norm_deviation_contract_type :=
  squared_norm_deviation


end NumStability.HDP.Contract

import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianNormDeviation.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the Euclidean norm of a standard Gaussian
vector has a dimension-independent sub-Gaussian tail around sqrt(n). -/
theorem gaussian_norm_deviation : gaussian_norm_deviation_contract_type :=
  NumStability.HDP.Vector.Gaussian.standardGaussianEuclideanNormDeviation_tail

set_option linter.style.nameCheck false in
theorem gaussian_norm_deviation_contract : gaussian_norm_deviation_contract_type :=
  gaussian_norm_deviation


end NumStability.HDP.Contract

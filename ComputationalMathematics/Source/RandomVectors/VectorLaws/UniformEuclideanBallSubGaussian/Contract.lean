import ComputationalMathematics.Source.RandomVectors.VectorLaws.UniformEuclideanBallSubGaussian.Signature

/-! normalized Lebesgue volume on the Euclidean ball of
radius `sqrt n` is sub-Gaussian with a dimension-free vector `psi_2` norm. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem uniform_euclidean_ball_sub_gaussian : uniform_euclidean_ball_sub_gaussian_contract_type :=
  NumStability.HDP.Vector.UniformBall.uniformSqrtDimensionBall_isSubGaussian_psiTwoNorm_le

set_option linter.style.nameCheck false in
theorem uniform_euclidean_ball_sub_gaussian_contract : uniform_euclidean_ball_sub_gaussian_contract_type :=
  uniform_euclidean_ball_sub_gaussian


end NumStability.HDP.Contract

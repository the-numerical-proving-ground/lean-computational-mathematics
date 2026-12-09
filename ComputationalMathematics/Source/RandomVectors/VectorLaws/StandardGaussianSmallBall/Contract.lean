import ComputationalMathematics.Source.RandomVectors.VectorLaws.StandardGaussianSmallBall.Signature

/-! the lower half-radius event for a standard Gaussian
vector has probability at most `2 exp (-c n)`. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem standard_gaussian_small_ball : standard_gaussian_small_ball_contract_type :=
  NumStability.HDP.Vector.Gaussian.standardGaussianEuclideanNorm_lowerHalf_tail

set_option linter.style.nameCheck false in
theorem standard_gaussian_small_ball_contract : standard_gaussian_small_ball_contract_type :=
  standard_gaussian_small_ball


end NumStability.HDP.Contract

import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianMarginalL2Distance.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- standard-Gaussian linear
marginals preserve Euclidean distance as scalar `L²` distance. -/
theorem gaussian_marginal_l2_distance : gaussian_marginal_l2_distance_contract_type := by
  intro n Ω _ μ _ X u v hX
  exact NumStability.HDP.Vector.Gaussian.scalarL2Distance_linearMarginal_of_isStandardNormal
    hX u v

set_option linter.style.nameCheck false in
theorem gaussian_marginal_l2_distance_contract : gaussian_marginal_l2_distance_contract_type :=
  gaussian_marginal_l2_distance


end NumStability.HDP.Contract

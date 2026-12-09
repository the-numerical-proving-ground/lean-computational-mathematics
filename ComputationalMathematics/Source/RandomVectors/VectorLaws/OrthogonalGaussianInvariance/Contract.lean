import ComputationalMathematics.Source.RandomVectors.VectorLaws.OrthogonalGaussianInvariance.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- multiplying a standard normal random
vector by a fixed orthogonal matrix preserves its standard normal law. -/
theorem orthogonal_gaussian_invariance : orthogonal_gaussian_invariance_contract_type := by
  intro n Ω _ μ X U hX
  exact
    NumStability.HDP.Vector.Gaussian.isStandardNormal_mulVec_orthogonalGroup U hX

set_option linter.style.nameCheck false in
theorem orthogonal_gaussian_invariance_contract : orthogonal_gaussian_invariance_contract_type :=
  orthogonal_gaussian_invariance


end NumStability.HDP.Contract

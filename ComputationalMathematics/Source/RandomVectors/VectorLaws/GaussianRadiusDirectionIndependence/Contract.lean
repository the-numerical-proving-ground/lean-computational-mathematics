import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianRadiusDirectionIndependence.Signature

/-! standard-Gaussian radius and direction are independent. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- The Euclidean norm of a positive-dimensional standard Gaussian vector is
independent of its radially normalized direction. -/
theorem gaussian_radius_direction_independence : gaussian_radius_direction_independence_contract_type := by
  intro d Omega _ mu X hX
  exact
    NumStability.HDP.Vector.Gaussian.indepFun_radius_direction_of_isStandardNormal
      d hX

set_option linter.style.nameCheck false in
theorem gaussian_radius_direction_independence_contract : gaussian_radius_direction_independence_contract_type :=
  gaussian_radius_direction_independence


end NumStability.HDP.Contract

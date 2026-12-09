import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianDirectionSphereLaw.Signature

/-! the direction of a standard Gaussian is uniform. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- A positive-dimensional standard Gaussian vector has the canonical uniform
law on the Euclidean unit sphere after radial normalization. -/
theorem gaussian_direction_sphere_law : gaussian_direction_sphere_law_contract_type := by
  intro d Omega _ mu X hX
  exact
    NumStability.HDP.Vector.Gaussian.hasLaw_gaussianUnitDirection_of_isStandardNormal
      d hX

set_option linter.style.nameCheck false in
theorem gaussian_direction_sphere_law_contract : gaussian_direction_sphere_law_contract_type :=
  gaussian_direction_sphere_law


end NumStability.HDP.Contract

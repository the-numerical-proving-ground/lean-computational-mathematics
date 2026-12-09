import ComputationalMathematics.Source.RandomVectors.VectorLaws.SphericalLaw.Signature

/-! contract for the spherical distribution in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a spherical random vector in `ℝⁿ` is
uniformly distributed on the Euclidean sphere centered at the origin with
radius `√n`. -/
theorem spherical_law :
    spherical_law__contract_type := by
  intro n Ω _ μ X _
  exact NumStability.HDP.Vector.Spherical.hasSphericalLaw_iff

set_option linter.style.nameCheck false in
theorem spherical_law__contract :
    spherical_law__contract_type :=
  spherical_law


end NumStability.HDP.Contract

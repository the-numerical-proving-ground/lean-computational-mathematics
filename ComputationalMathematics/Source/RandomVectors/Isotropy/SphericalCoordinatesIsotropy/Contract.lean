import ComputationalMathematics.Source.RandomVectors.Isotropy.SphericalCoordinatesIsotropy.Signature

/-! contract for the isotropy assertion in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a random vector uniformly distributed
on the Euclidean sphere of radius `√n` is isotropic. -/
theorem spherical_coordinates_isotropy : spherical_coordinates_isotropy_contract_type := by
  intro n Ω _ μ X hn hX
  exact NumStability.HDP.Vector.Spherical.isIsotropic_of_hasSphericalLaw hn hX

set_option linter.style.nameCheck false in
theorem spherical_coordinates_isotropy_contract : spherical_coordinates_isotropy_contract_type :=
  spherical_coordinates_isotropy


end NumStability.HDP.Contract

import ComputationalMathematics.Source.RandomVectors.VectorLaws.SphericalCoordinateMarginal.Signature

/-! contract for the non-independence assertion in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- with its necessary effective-domain
condition made explicit: in dimension at least two, the coordinates of a
spherically distributed vector are not mutually independent. -/
theorem spherical_coordinate_marginal : spherical_coordinate_marginal_contract_type := by
  intro n Ω _ μ X hn hX
  exact NumStability.HDP.Vector.Spherical.not_iIndepFun_of_hasSphericalLaw hn hX

/-- The omitted dimension condition is necessary: in dimension one the
singleton coordinate family is independent. -/
theorem spherical_coordinate_marginal_dimension_one_obstruction :
    spherical_coordinate_marginal_dimension_one_obstruction__contract_type :=
  NumStability.HDP.Vector.Spherical.one_dimensional_coordinates_independent

set_option linter.style.nameCheck false in
theorem spherical_coordinate_marginal_contract : spherical_coordinate_marginal_contract_type :=
  spherical_coordinate_marginal


end NumStability.HDP.Contract

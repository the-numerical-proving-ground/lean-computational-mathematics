import ComputationalMathematics.Source.RandomVectors.Geometry.ArccosApproximationBound.Signature

/-! Display: the explicit numerical arccos bound used by randomized
hyperplane rounding. -/

namespace NumStability.HDP.Contract

theorem arccos_approximation_bound : arccos_approximation_bound_contract_type := by
  intro t ht
  constructor
  · rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp [Real.pi_ne_zero]
  · norm_num
    exact NumStability.HDP.Graph.goemansWilliamson_arccos_bound ht

set_option linter.style.nameCheck false in
theorem arccos_approximation_bound_contract : arccos_approximation_bound_contract_type :=
  arccos_approximation_bound


end NumStability.HDP.Contract

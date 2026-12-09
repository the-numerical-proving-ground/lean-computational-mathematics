import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.HyperplaneSignRounding.Signature

/-! Display: randomized hyperplane labels after choosing the normal vector. -/

namespace NumStability.HDP.Contract

theorem hyperplane_sign_rounding : hyperplane_sign_rounding_contract_type := by
  intro n X g i
  constructor
  · exact NumStability.HDP.Graph.hyperplaneSign_value (X i) g
  · intro h
    exact NumStability.HDP.Graph.hyperplaneSign_value_eq_real_sign (X i) g h

set_option linter.style.nameCheck false in
theorem hyperplane_sign_rounding_contract : hyperplane_sign_rounding_contract_type :=
  hyperplane_sign_rounding


end NumStability.HDP.Contract

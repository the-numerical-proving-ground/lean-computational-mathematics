import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.HyperplaneOppositeSignProbability.Signature

/-! the Gaussian separation probability is angle divided by
`π`. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem hyperplane_opposite_sign_probability : hyperplane_opposite_sign_probability_contract_type := by
  intro n u v hu hv
  exact NumStability.HDP.Graph.gaussianHyperplaneOppositeProbability_eq_angle_div_pi
    u v hu hv

set_option linter.style.nameCheck false in
theorem hyperplane_opposite_sign_probability_contract : hyperplane_opposite_sign_probability_contract_type :=
  hyperplane_opposite_sign_probability


end NumStability.HDP.Contract

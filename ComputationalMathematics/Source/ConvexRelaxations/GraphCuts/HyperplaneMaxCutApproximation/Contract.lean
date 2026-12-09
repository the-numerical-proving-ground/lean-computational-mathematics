import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.HyperplaneMaxCutApproximation.Signature

/-! the `0.878` Gaussian hyperplane-rounding approximation
chain for maximum cut. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem hyperplane_max_cut_approximation : hyperplane_max_cut_approximation_contract_type := by
  intro n G _ X hX
  exact NumStability.HDP.Graph.goemansWilliamson_approximation_of_optimizer G X hX

set_option linter.style.nameCheck false in
theorem hyperplane_max_cut_approximation_contract : hyperplane_max_cut_approximation_contract_type :=
  hyperplane_max_cut_approximation


end NumStability.HDP.Contract

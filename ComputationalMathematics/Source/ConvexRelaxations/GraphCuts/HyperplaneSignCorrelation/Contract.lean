import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.HyperplaneSignCorrelation.Signature

/-! Grothendieck's Gaussian sign-correlation identity. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem hyperplane_sign_correlation : hyperplane_sign_correlation_contract_type := by
  intro n u v hu hv
  exact NumStability.HDP.Graph.grothendieckSignCorrelation u v hu hv

set_option linter.style.nameCheck false in
theorem hyperplane_sign_correlation_contract : hyperplane_sign_correlation_contract_type :=
  hyperplane_sign_correlation


end NumStability.HDP.Contract

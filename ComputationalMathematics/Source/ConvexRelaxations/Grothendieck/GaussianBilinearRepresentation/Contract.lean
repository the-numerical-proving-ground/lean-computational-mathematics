import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.GaussianBilinearRepresentation.Signature

/-! Display: Euclidean inner products realized as correlations of
standard-Gaussian linear marginals. -/

namespace NumStability.HDP.Contract

theorem gaussian_bilinear_representation : gaussian_bilinear_representation_contract_type := by
  intro m n A
  exact NumStability.HDP.Optimization.bipartiteUnitMaximum_gaussian_identity A

set_option linter.style.nameCheck false in
theorem gaussian_bilinear_representation_contract : gaussian_bilinear_representation_contract_type :=
  gaussian_bilinear_representation


end NumStability.HDP.Contract

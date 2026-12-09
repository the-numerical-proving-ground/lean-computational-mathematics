import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.QuadraticCubicFeatureIdentity.Signature

/-! a direct sum of scaled second and third tensor powers
realizes the kernel `2 ⟪u,v⟫² + 5 ⟪u,v⟫³`. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem quadratic_cubic_feature_identity : quadratic_cubic_feature_identity_contract_type := by
  intro n u v
  exact NumStability.HDP.Tensor.quadraticCubicFeature_inner u v

set_option linter.style.nameCheck false in
theorem quadratic_cubic_feature_identity_contract : quadratic_cubic_feature_identity_contract_type :=
  quadratic_cubic_feature_identity


end NumStability.HDP.Contract

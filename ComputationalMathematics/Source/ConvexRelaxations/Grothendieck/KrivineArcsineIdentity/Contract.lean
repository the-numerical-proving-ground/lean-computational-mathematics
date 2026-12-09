import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.KrivineArcsineIdentity.Signature

/-! Display: the normalized arcsine identity for the two Krivine
feature maps. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem krivine_arcsine_identity : krivine_arcsine_identity_contract_type := by
  intro n u v hu hv
  exact NumStability.HDP.Tensor.krivineFeature_arcsin u v hu hv

set_option linter.style.nameCheck false in
theorem krivine_arcsine_identity_contract : krivine_arcsine_identity_contract_type :=
  krivine_arcsine_identity


end NumStability.HDP.Contract

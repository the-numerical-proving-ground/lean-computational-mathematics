import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.KrivineUnitFeatures.Signature

/-! normalized signed sine-series features map the Euclidean unit
sphere to a Hilbert unit sphere and satisfy Krivine's arcsine identity. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem krivine_unit_features : krivine_unit_features_contract_type := by
  intro n u v hu hv
  exact ⟨(NumStability.HDP.Tensor.krivineFeature_norm u hu).1,
    (NumStability.HDP.Tensor.krivineFeature_norm v hv).2,
    NumStability.HDP.Tensor.krivineFeature_arcsin u v hu hv⟩

set_option linter.style.nameCheck false in
theorem krivine_unit_features_contract : krivine_unit_features_contract_type :=
  krivine_unit_features


end NumStability.HDP.Contract

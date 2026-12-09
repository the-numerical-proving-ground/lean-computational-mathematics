import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.RealFeatureMapCharacterization.Signature

/-! Display: a real Hilbert-space feature map represents its kernel by
pairwise inner products. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem real_feature_map_characterization : real_feature_map_characterization_contract_type := by
  intro X H _ _ _ K Φ
  exact NumStability.HDP.Kernel.isRealFeatureMap_iff K Φ

set_option linter.style.nameCheck false in
theorem real_feature_map_characterization_contract : real_feature_map_characterization_contract_type :=
  real_feature_map_characterization


end NumStability.HDP.Contract

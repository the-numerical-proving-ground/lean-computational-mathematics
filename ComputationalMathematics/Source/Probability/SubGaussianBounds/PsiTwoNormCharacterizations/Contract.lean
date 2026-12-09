import ComputationalMathematics.Source.Probability.SubGaussianBounds.PsiTwoNormCharacterizations.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable contract module for the gauge-facing ψ₂
    characterization theorem. -/

namespace NumStability.HDP.Contract

theorem psi2_norm_characterizations_contract
    : psi2_norm_characterizations_contract_type := by
  intro Ω inst Ωμ instμ X hCenter
  exact NumStability.HDP.Contract.psi2_norm_characterizations hCenter

end NumStability.HDP.Contract

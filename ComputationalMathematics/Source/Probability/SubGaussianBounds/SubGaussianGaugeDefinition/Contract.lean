import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianGaugeDefinition.Signature

/-! Stable contract module for.

The semantic module owns the value-level forwarding declaration; this module
checks it against a proof-free proposition for source and cross-unit audits.
-/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
theorem sub_gaussian_gauge_definition_contract :
    sub_gaussian_gauge_definition_contract_type := by
  intro Ω instΩ μ instμ X hX
  exact sub_gaussian_contracts hX


end NumStability.HDP.Contract

import ComputationalMathematics.Source.Probability.OrliczSpaces.OrliczNormSpace.Signature
import ComputationalMathematics.HDP.Scalar.SubExponentialOrliczDefinitions

/-! Stable contract module for the Orlicz norm and space definitions. -/

namespace NumStability.HDP.Contract

theorem orlicz_norm_space_exact :
    orlicz_norm_space_contract_type :=
  NumStability.HDP.Scalar.SubExponential.orliczGauge_and_member_definitions

theorem orlicz_norm_space_contract :
    orlicz_norm_space_contract_type := by
  exact orlicz_norm_space_exact

end NumStability.HDP.Contract

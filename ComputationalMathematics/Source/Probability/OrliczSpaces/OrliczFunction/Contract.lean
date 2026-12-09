import ComputationalMathematics.Source.Probability.OrliczSpaces.OrliczFunction.Signature
import ComputationalMathematics.HDP.Scalar.SubExponentialOrliczDefinitions

/-! Stable contract module for the Orlicz-function definition. -/

namespace NumStability.HDP.Contract

theorem orlicz_function_exact :
    orlicz_function_contract_type :=
  NumStability.HDP.Scalar.SubExponential.exists_orliczFunction_toFun_iff

theorem orlicz_function_contract :
    orlicz_function_contract_type := by
  exact orlicz_function_exact

end NumStability.HDP.Contract

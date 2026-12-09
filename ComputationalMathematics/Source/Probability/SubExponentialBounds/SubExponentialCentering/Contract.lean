import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialCentering.Signature
import ComputationalMathematics.HDP.Scalar.SubExponentialCentering

/-! Stable contract module for. -/

namespace NumStability.HDP.Contract

open MeasureTheory
open scoped ENNReal

theorem sub_exponential_centering_exact : sub_exponential_centering_contract_type :=
  NumStability.HDP.Scalar.SubExponential.centeredSubExponentialPsiOneNorm_uniform

theorem sub_exponential_centering_contract : sub_exponential_centering_contract_type := by
  exact sub_exponential_centering_exact

end NumStability.HDP.Contract

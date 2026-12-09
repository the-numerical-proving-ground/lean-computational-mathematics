import ComputationalMathematics.Source.Probability.OrliczSpaces.OrliczQuotientNorm.Signature

/-! Stable contract module for. -/

namespace NumStability.HDP.Contract

open MeasureTheory
open NumStability.HDP.Scalar.SubExponential

theorem orlicz_quotient_norm_exact : orlicz_quotient_norm_contract_type := by
  intro Ω _ μ _ ψ
  exact orliczAEEqSpace_norm_axioms ψ μ

theorem orlicz_quotient_norm_contract : orlicz_quotient_norm_contract_type := by
  exact orlicz_quotient_norm_exact

end NumStability.HDP.Contract

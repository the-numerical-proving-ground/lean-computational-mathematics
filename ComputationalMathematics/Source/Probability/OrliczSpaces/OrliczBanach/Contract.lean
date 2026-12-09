import ComputationalMathematics.Source.Probability.OrliczSpaces.OrliczBanach.Signature

/-! Stable contract for the Orlicz-space Banach assertion. -/

namespace NumStability.HDP.Contract

open MeasureTheory
open NumStability.HDP.Scalar.SubExponential

theorem orlicz_banach_exact :
    orlicz_banach_contract_type := by
  intro Ω _ μ _ ψ
  exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

theorem orlicz_banach_contract :
    orlicz_banach_contract_type := by
  exact orlicz_banach_exact

end NumStability.HDP.Contract

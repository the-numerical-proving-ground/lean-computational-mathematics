import ComputationalMathematics.Source.Probability.OrliczSpaces.PowerOrliczGauge.Signature

/-! Stable contract for. -/

namespace NumStability.HDP.Contract

theorem power_orlicz_gauge_exact :
    power_orlicz_gauge_contract_type := by
  intro Ω _ μ _ p hp X hX
  exact
    (NumStability.HDP.Scalar.SubExponential.canonicalPowerOrliczCoincidence μ p hp).2 X hX

theorem power_orlicz_gauge_contract :
    power_orlicz_gauge_contract_type := by
  exact power_orlicz_gauge_exact

end NumStability.HDP.Contract

import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.NonnegativePowerSeriesExpansion.Signature

/-! Display: a globally convergent real power series with nonnegative
coefficients represents its function by the corresponding infinite sum. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem nonnegative_power_series_expansion : nonnegative_power_series_expansion_contract_type := by
  intro f a _ h x
  exact h.eq_tsum x

set_option linter.style.nameCheck false in
theorem nonnegative_power_series_expansion_contract : nonnegative_power_series_expansion_contract_type :=
  nonnegative_power_series_expansion


end NumStability.HDP.Contract

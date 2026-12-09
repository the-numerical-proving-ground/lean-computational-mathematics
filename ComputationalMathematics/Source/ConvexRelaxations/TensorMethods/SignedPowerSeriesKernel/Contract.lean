import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.SignedPowerSeriesKernel.Signature

/-! an arbitrary globally convergent real power series is
realized as a cross-inner-product kernel by splitting coefficient magnitudes
and signs between two Hilbert-space feature maps. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem signed_power_series_kernel : signed_power_series_kernel_contract_type := by
  intro n f a hseries u v
  exact ⟨NumStability.HDP.Tensor.signedPowerSeriesFeature_inner f a hseries u v,
    NumStability.HDP.Tensor.absolute_signed_powerSeriesFeature_norm_sq f a hseries u⟩

set_option linter.style.nameCheck false in
theorem signed_power_series_kernel_contract : signed_power_series_kernel_contract_type :=
  signed_power_series_kernel


end NumStability.HDP.Contract

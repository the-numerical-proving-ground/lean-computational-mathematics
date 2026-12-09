import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.PowerKernelFeature.Signature

/-! tensor powers provide Hilbert-space feature maps for power
kernels. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem power_kernel_feature :
    power_kernel_feature__contract_type := by
  intro n k
  exact ⟨NumStability.HDP.Tensor.powerFeature k,
    fun _ => rfl,
    NumStability.HDP.Tensor.powerFeature_inner k⟩

set_option linter.style.nameCheck false in
theorem power_kernel_feature__contract :
    power_kernel_feature__contract_type :=
  power_kernel_feature


end NumStability.HDP.Contract

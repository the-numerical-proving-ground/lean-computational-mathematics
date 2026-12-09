import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.PositiveSemidefiniteKernel.Signature

/-! a positive-semidefinite kernel is one whose finite Gram
matrices are positive semidefinite. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem psd_kernel_def :
    psd_kernel_def__contract_type := by
  intro X K
  exact NumStability.HDP.Kernel.isPositiveSemidefinite_iff K

set_option linter.style.nameCheck false in
theorem psd_kernel_def__contract :
    psd_kernel_def__contract_type :=
  psd_kernel_def


end NumStability.HDP.Contract

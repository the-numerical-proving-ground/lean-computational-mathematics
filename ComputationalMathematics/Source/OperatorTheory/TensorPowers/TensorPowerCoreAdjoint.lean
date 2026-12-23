/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductOperators
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerCoreAdjointSpec

/-! # Tensor Power Core Adjoint -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory
open FiniteCoreOperators

theorem tensorPowerCoreAdjoint : Specifications.tensorPowerCoreAdjoint.{u} := by
  intro H _ _ _ c k _ A
  exact tensorAdjoint_map c (fun _ : Fin k => A)
end NumStability.OperatorTheory

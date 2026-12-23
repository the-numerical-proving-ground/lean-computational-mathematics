/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerMultiplicationSpec

/-! # Tensor Power Multiplication -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem tensorPowerMultiplication : Specifications.tensorPowerMultiplication.{u} := by
  intro H _ _ _ k _ A B
  exact (PiTensorProduct.map_comp (fun _ : Fin k => A) (fun _ : Fin k => B)).symm

end NumStability.OperatorTheory

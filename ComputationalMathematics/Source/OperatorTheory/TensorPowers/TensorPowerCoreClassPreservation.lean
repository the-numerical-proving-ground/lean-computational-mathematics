/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductOperators
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerCoreClassPreservationSpec

/-! # Tensor Power Core Class Preservation -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory
open FiniteCoreOperators

theorem tensorPowerCoreClassPreservation : Specifications.tensorPowerCoreClassPreservation.{u} := by
  intro H _ _ _ c k _ A
  exact tensorMap_classes (ι := Fin k) c A
end NumStability.OperatorTheory

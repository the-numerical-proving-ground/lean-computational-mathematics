/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorQuotientCoherence
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorNamedOperands

/-! # Multifactor Scalar Action specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Tensor construction with compatibility between complex scaling in a slot and on the quotient. -/
def multifactorTensorConstructionWithScalarActions : Prop :=
  NamedMultifactor.severalFactorTensorConstruction.{u} ∧ NamedMultifactor.tensorPowerDimension.{u}

end NumStability.OperatorTheory.Specifications

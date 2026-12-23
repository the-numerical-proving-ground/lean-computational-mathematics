/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorScalarActionSpec
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorPairings

/-! # Multifactor Scalar Laws -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem multifactorTensorConstructionWithScalarActions :
    Specifications.multifactorTensorConstructionWithScalarActions.{u} :=
  multifactorNamedOperands


end NumStability.OperatorTheory

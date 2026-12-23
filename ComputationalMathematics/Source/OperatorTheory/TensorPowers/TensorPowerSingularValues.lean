/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductAbsoluteValue
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerSingularValuesSpec

/-! # Tensor Power Singular Values -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory
open FiniteCoreOperators

theorem tensorPowerSingularValueMembership :
    Specifications.tensorPowerSingularValueMembership.{u} := by
  intro H _ _ _ c k _ A σ hσ
  exact tensorAbsoluteValue_hasEigenvalue_real c A σ hσ
end NumStability.OperatorTheory

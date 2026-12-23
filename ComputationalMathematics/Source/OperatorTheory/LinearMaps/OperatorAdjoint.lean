/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorMatricesSpec

/-! # Operator Adjoint -/

set_option autoImplicit false
universe u v

namespace NumStability.OperatorTheory

theorem operatorAdjoint : Specifications.operatorAdjoint.{u, v} := by
  intro H K _ _ _ _ _ _ A
  constructor
  · intro x z
    exact (LinearMap.adjoint_inner_left A x z).symm
  · intro B hB
    apply (LinearMap.eq_adjoint_iff B A).2
    intro z x
    exact (hB x z).symm

end NumStability.OperatorTheory

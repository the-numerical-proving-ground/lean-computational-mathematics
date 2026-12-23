/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitionSpec

/-! # Wedge Definition -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory

theorem wedgeDefinition : Specifications.wedgeDefinition.{u} := by
  intro H _ _ _ k hk x
  rfl

end NumStability.OperatorTheory

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.ExteriorSpaceDefinitionSpec

/-! # Exterior Space Definition -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory

theorem exteriorSpaceDefinition : Specifications.exteriorSpaceDefinition.{u} := by
  intro H _ _ _ k hk
  rfl

end NumStability.OperatorTheory

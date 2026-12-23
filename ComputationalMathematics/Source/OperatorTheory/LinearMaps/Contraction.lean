/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.ContractionSpec
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorNormUnitSphere

/-! # Contraction -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

theorem contractionNotation : Specifications.contractionNotation.{u} := by
  intro H _ _ _ A
  rfl

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

end NumStability.OperatorTheory

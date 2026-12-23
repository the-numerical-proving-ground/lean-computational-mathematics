/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRangeDefinitionSpec

/-! # Numerical Range Definition -/

set_option autoImplicit false

namespace NumStability.OperatorTheory

theorem numericalRangeDefinition : Specifications.numericalRangeDefinition := by
  intro H _ _ _ A z
  rfl

end NumStability.OperatorTheory

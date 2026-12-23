/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.AbsoluteValuePositiveRootSpec

/-! # Absolute Value Positive Root -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem absoluteValuePositiveRoot : Specifications.absoluteValuePositiveRootChoice.{u} := by
  intro H _ _ _ A
  exact ⟨LinearMap.isPositive_adjoint_comp_self A,
    NumStability.positiveSquareRoot_isPositive _ _,
    NumStability.positiveSquareRoot_comp_self _ _,
    fun B hB hsq => NumStability.positiveSquareRoot_unique _ _ B hB hsq⟩

end NumStability.OperatorTheory

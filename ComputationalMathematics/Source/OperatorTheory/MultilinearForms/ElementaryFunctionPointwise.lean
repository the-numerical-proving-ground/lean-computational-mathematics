/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.MultilinearForms.ElementaryFunctionPointwiseSpec

/-! # Elementary Function Pointwise -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

theorem elementaryFunctionPointwiseCharacterization :
    Specifications.elementaryFunctionPointwiseCharacterization.{u} := by
  unfold Specifications.elementaryFunctionPointwiseCharacterization
  intro H _ _ _ F hF
  unfold Specifications.elementaryFunction
  exact and_iff_right hF

end NumStability.OperatorTheory

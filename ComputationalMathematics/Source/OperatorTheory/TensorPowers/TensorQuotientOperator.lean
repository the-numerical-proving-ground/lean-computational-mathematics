/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentation
import ComputationalMathematics.Analysis.TensorProduct.PresentationMap
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientOperatorSpec

/-! # Tensor Quotient Operator -/

set_option autoImplicit false
noncomputable section
universe u v

namespace NumStability.OperatorTheory

theorem tensorQuotientOperator : Specifications.tensorQuotientOperator.{u, v} := by
  intro H K _ _ _ _ _ _ F symbol generators R Q project
  refine ⟨TensorPresentation.conjugateFunctionalEquiv,
    TensorPresentation.conjugateFunctionalEquiv_project, ?_⟩
  intro A B
  exact ⟨TensorPresentation.map A B, TensorPresentation.map_symbol A B,
    TensorPresentation.map_project A B, TensorPresentation.map_representatives A B,
    TensorPresentation.map_unique A B⟩

end NumStability.OperatorTheory

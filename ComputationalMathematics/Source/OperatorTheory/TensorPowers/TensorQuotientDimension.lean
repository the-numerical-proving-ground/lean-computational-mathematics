/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentation
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentationInnerProduct
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientHilbertSpec

/-! # Tensor Quotient Dimension -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory

theorem tensorQuotientDimension : Specifications.tensorQuotientDimension.{u} := by
  intro H _ _ _ F symbol generators R Q project
  refine ⟨TensorPresentation.conjugateFunctionalEquiv,
    TensorPresentation.conjugateFunctionalEquiv_project,
    TensorPresentation.finiteDimensional_space, ?_, ?_⟩
  · simpa only [pow_two] using! (TensorPresentation.finrank_space (𝕜 := ℂ) (H := H) (K := H))
  · rw [← (TensorPresentation.conjugateFunctionalEquiv (H := H) (K := H)).finrank_eq]
    exact (TensorPresentation.finrank_space (𝕜 := ℂ) (H := H) (K := H)).trans (pow_two _).symm

end NumStability.OperatorTheory

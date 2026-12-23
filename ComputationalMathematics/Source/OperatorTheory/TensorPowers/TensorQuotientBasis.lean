/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentation
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentationInnerProduct
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientHilbertSpec

/-! # Tensor Quotient Basis -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory

theorem tensorQuotientBasis : Specifications.tensorQuotientBasis.{u} := by
  intro H _ _ _ F symbol generators R Q project
  refine ⟨TensorPresentation.conjugateFunctionalEquiv,
    TensorPresentation.conjugateFunctionalEquiv_project,
    TensorPresentation.productInnerCore,
    TensorPresentation.productInner_symbol, TensorPresentation.productInner_project,
    ?_, ?_⟩
  · intro B hB s t
    exact LinearMap.congr_fun
      (LinearMap.congr_fun (TensorPresentation.productInner_unique B hB) s) t
  · intro e f
    exact ⟨TensorPresentation.productOrthonormalBasis e f,
      TensorPresentation.productOrthonormalBasis_apply e f⟩

end NumStability.OperatorTheory

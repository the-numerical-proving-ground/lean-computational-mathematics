/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentation
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientIdentificationSpec

/-! # Tensor Quotient Identification -/

set_option autoImplicit false
noncomputable section
universe u v

namespace NumStability.OperatorTheory

theorem tensorQuotientFunctionalIdentification :
    Specifications.tensorQuotientFunctionalIdentification.{u, v} := by
  intro H K _ _ _ _ _ _ F symbol generators R Q project
  refine ⟨R.mkQ_surjective, R.ker_mkQ, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact (Submodule.Quotient.mk_eq_zero R).mpr (Submodule.subset_span hr)
  · intro E E'
    exact Submodule.Quotient.eq R
  · exact ⟨TensorPresentation.bilinear ℂ H K, fun _ _ => rfl⟩
  · refine ⟨TensorPresentation.conjugateFunctionalEquiv,
      TensorPresentation.bilinearFunctionalEquiv,
      TensorPresentation.conjugateFunctionalEquiv_project,
      TensorPresentation.bilinearFunctionalEquiv_project,
      TensorPresentation.bilinearFunctionalEquiv_apply, ?_, ?_⟩
    · intro c x y u v
      change TensorPresentation.conjugateFunctionalEquiv.toLinearMap
        (TensorPresentation.project ℂ H K (c • TensorPresentation.symbol ℂ H K x y)) u v = _
      rw [TensorPresentation.conjugateFunctionalEquiv_project]
      simp [TensorPresentation.symbol]
    · intro c x y u v
      change TensorPresentation.bilinearFunctionalEquiv.toLinearMap
        (TensorPresentation.project ℂ H K (c • TensorPresentation.symbol ℂ H K x y)) u v = _
      rw [TensorPresentation.bilinearFunctionalEquiv_project]
      simp [TensorPresentation.symbol]

end NumStability.OperatorTheory

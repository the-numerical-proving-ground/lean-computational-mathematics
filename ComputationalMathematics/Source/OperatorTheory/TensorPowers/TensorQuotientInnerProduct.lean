/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentation
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPresentationInnerProduct
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientHilbertSpec

/-! # Tensor Quotient Inner Product -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory

theorem tensorQuotientInnerProduct : Specifications.tensorQuotientInnerProduct.{u} := by
  intro H _ _ _ F symbol generators R Q project
  refine ⟨TensorPresentation.conjugateFunctionalEquiv,
    TensorPresentation.conjugateFunctionalEquiv_project,
    TensorPresentation.productInnerCore,
    TensorPresentation.productInner_symbol, TensorPresentation.productInner_project,
    ?_, ?_, ?_⟩
  · intro t
    let : NormedAddCommGroup Q := TensorPresentation.productNormedAddCommGroup (𝕜 := ℂ) (H := H) (K := H)
    let : InnerProductSpace ℂ Q := TensorPresentation.productInnerProductSpace (𝕜 := ℂ) (H := H) (K := H)
    change (inner ℂ t t).im = 0 ∧ 0 ≤ (inner ℂ t t).re ∧ (inner ℂ t t = 0 ↔ t = 0)
    exact ⟨inner_self_im (𝕜 := ℂ) (x := t),
      inner_self_nonneg (𝕜 := ℂ) (x := t), inner_self_eq_zero (𝕜 := ℂ) (x := t)⟩
  · intro E E' D D' hE hD
    have hs : project E = project E' := (Submodule.Quotient.eq R).mpr hE
    have ht : project D = project D' := (Submodule.Quotient.eq R).mpr hD
    calc
      _ = TensorPresentation.productInner (project E) (project D) :=
        (TensorPresentation.productInner_project E D).symm
      _ = TensorPresentation.productInner (project E') (project D') := by rw [hs, ht]
      _ = _ := TensorPresentation.productInner_project E' D'
  · intro B hB s t
    exact LinearMap.congr_fun
      (LinearMap.congr_fun (TensorPresentation.productInner_unique B hB) s) t

end NumStability.OperatorTheory

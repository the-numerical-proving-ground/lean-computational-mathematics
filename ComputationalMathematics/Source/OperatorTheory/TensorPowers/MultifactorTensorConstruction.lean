/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.DependentTensorPresentationFunctionals
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorTensorConstructionSpec
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerDimension

/-! # Multifactor Tensor Construction -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory

open PiTensorPresentation

set_option backward.isDefEq.respectTransparency false in

theorem severalFactorTensorConstruction : Specifications.severalFactorTensorConstruction.{u} := by
  intro k _ H _ _ _
  refine ⟨conjugateFunctionalEquiv, multilinearFunctionalEquiv,
    ⟨conjugateFunctionalEquiv_project, multilinearFunctionalEquiv_project,
      multilinearFunctionalEquiv_apply⟩,
    productInnerCore, ?_, ?_⟩
  · refine ⟨productInnerCore_symbol, productInnerCore_project, ?_,
      productInnerCore_project_eq, productInnerCore_unique⟩
    intro q
    let : NormedAddCommGroup (Space ℂ H) := (productInnerCore (H := H)).toNormedAddCommGroup
    let : InnerProductSpace ℂ (Space ℂ H) :=
      InnerProductSpace.ofCore (productInnerCore (H := H)).toCore
    change (inner ℂ q q).im = 0 ∧ 0 ≤ (inner ℂ q q).re ∧ (inner ℂ q q = 0 ↔ q = 0)
    exact ⟨inner_self_im (𝕜 := ℂ) (x := q),
      inner_self_nonneg (𝕜 := ℂ) (x := q), inner_self_eq_zero (𝕜 := ℂ) (x := q)⟩
  · intro e
    refine ⟨productOrthonormalBasis e, productOrthonormalBasis_apply e,
      conjugateFunctionalEquiv_basis_coefficient e, ?_⟩
    intro F
    refine ⟨fun p => F (fun i => e i (p i)), conjugateFunctionalEquiv_basis_expansion e F, ?_⟩
    intro c hc
    funext p
    exact conjugateFunctionalEquiv_basis_expansion_unique e F c hc p

theorem multifactorTensorConstruction : Specifications.multifactorTensorConstruction.{u} :=
  ⟨severalFactorTensorConstruction, tensorPowerDimension⟩

end NumStability.OperatorTheory

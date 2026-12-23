/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.MixedTensorFunctionalEquivalence
import ComputationalMathematics.Analysis.Multilinear.ScalarTwistConjugation
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MixedTensorFunctionalIdentificationSpec

/-! # Mixed Tensor Functional Identification -/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory

open MultilinearForms

theorem mixedLiteralFunctionalIdentification : Specifications.mixedLiteralFunctionalIdentification.{u} := by
  intro k _ H _ _ _ conjugate
  refine ⟨⟨mixedTensorQuotientFunctionalEquiv (H := H) conjugate,
    mixedTensorQuotientFunctionalEquiv_apply conjugate⟩,
    mixedTensorQuotientFunctional_project conjugate, ?_,
    mixedTensorQuotientFunctional_isMixedSemilinear conjugate, ?_⟩
  · intro E v
    rw [mixedTensorQuotientFunctional_project]
    have hslot (x : ∀ i, ScalarTwist (!conjugate i) (H i)) (i : Fin k) :
        star (if conjugate i then inner ℂ (v i) (show H i from x i)
              else inner ℂ (show H i from x i) (v i)) =
          if conjugate i then inner ℂ (show H i from x i) (v i)
          else inner ℂ (v i) (show H i from x i) := by
      cases h : conjugate i <;> simp [inner_conj_symm]
    simp only [Finsupp.sum, star_sum, star_mul, star_prod, hslot, mul_comm]
  · intro f hf
    exact ⟨existsUnique_mixedLiteralFunctional conjugate f hf, hf.star⟩

end NumStability.OperatorTheory

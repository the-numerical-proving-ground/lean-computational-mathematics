/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PresentationMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Tensor Quotient Inverse specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Inverse of the induced tensor action of two invertible operators. -/
def tensorQuotientInverse : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A B Ainv Binv : H →ₗ[ℂ] H),
    A.comp Ainv = LinearMap.id → Ainv.comp A = LinearMap.id →
    B.comp Binv = LinearMap.id → Binv.comp B = LinearMap.id →
    let T := TensorPresentation.Space ℂ H H
    let L : T →ₗ[ℂ] T := TensorPresentation.map A B
    let K : T →ₗ[ℂ] T := TensorPresentation.map Ainv Binv
    IsUnit L ∧ L.comp K = LinearMap.id ∧ K.comp L = LinearMap.id ∧
      ∀ C : T →ₗ[ℂ] T, L.comp C = LinearMap.id → C.comp L = LinearMap.id → C = K

end NumStability.OperatorTheory.Specifications

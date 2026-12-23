/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorSubspaceOperators
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-! # Symmetry Power Adjoint specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Adjoint of each restricted tensor map induced by the adjoint of the factor map. -/
def symmetryPowerAdjoint : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    let E := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H))
    let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H))
    PiTensorProduct.subspaceAdjoint E (PiTensorProduct.exteriorTensorMap A) =
      PiTensorProduct.exteriorTensorMap (LinearMap.adjoint A) ∧
    PiTensorProduct.subspaceAdjoint S (PiTensorProduct.symmetricTensorMap A) =
      PiTensorProduct.symmetricTensorMap (LinearMap.adjoint A)

end NumStability.OperatorTheory.Specifications

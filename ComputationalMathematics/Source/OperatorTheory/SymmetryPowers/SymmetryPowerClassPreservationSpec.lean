/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorSubspaceOperators
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-! # Symmetry Power Class Preservation specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Preservation of operator classes on alternating and symmetric powers. -/
def symmetryPowerClassPreservation : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    let E := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H))
    let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H))
    let EA := PiTensorProduct.exteriorTensorMap (ι := Fin k) A
    let SA := PiTensorProduct.symmetricTensorMap (ι := Fin k) A
    ((LinearMap.adjoint A = A → PiTensorProduct.subspaceAdjoint E EA = EA) ∧
    ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
        (LinearMap.adjoint A).comp A = LinearMap.id) →
      EA.comp (PiTensorProduct.subspaceAdjoint E EA) = LinearMap.id ∧
        (PiTensorProduct.subspaceAdjoint E EA).comp EA = LinearMap.id) ∧
    (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
      EA.comp (PiTensorProduct.subspaceAdjoint E EA) = (PiTensorProduct.subspaceAdjoint E EA).comp EA) ∧
    (A.IsPositive → PiTensorProduct.subspaceIsPositive E EA)) ∧
    ((LinearMap.adjoint A = A → PiTensorProduct.subspaceAdjoint S SA = SA) ∧
    ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
        (LinearMap.adjoint A).comp A = LinearMap.id) →
      SA.comp (PiTensorProduct.subspaceAdjoint S SA) = LinearMap.id ∧
        (PiTensorProduct.subspaceAdjoint S SA).comp SA = LinearMap.id) ∧
    (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
      SA.comp (PiTensorProduct.subspaceAdjoint S SA) = (PiTensorProduct.subspaceAdjoint S SA).comp SA) ∧
    (A.IsPositive → PiTensorProduct.subspaceIsPositive S SA))

end NumStability.OperatorTheory.Specifications

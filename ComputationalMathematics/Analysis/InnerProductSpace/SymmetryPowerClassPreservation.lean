/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerOperatorLaws

/-!
# Operator classes of symmetry power restrictions

The inherited adjoint and the restrictions of composition, identity and
positivity give the separate preservation laws for both full symmetry spans.
-/

set_option autoImplicit false
noncomputable section
namespace PiTensorProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace
private local instance : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  NumStability.FiniteCoreOperators.tensorFiniteDimensional

/-- The full exterior restriction preserves the four classes as separate forward implications. -/
theorem exteriorTensorMap_classes (A : H →ₗ[ℂ] H) :
    let E := Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))
    let T := exteriorTensorMap (ι := Fin k) A
    (LinearMap.adjoint A = A → subspaceAdjoint E T = T) ∧
    ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
        (LinearMap.adjoint A).comp A = LinearMap.id) →
      T.comp (subspaceAdjoint E T) = LinearMap.id ∧
        (subspaceAdjoint E T).comp T = LinearMap.id) ∧
    (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
      T.comp (subspaceAdjoint E T) = (subspaceAdjoint E T).comp T) ∧
    (A.IsPositive → subspaceIsPositive E T) := by
  dsimp only
  refine ⟨?_, ?_, ?_, exteriorTensorMap_isPositive k A⟩
  · intro hA
    rw [exteriorTensorMap_adjoint, hA]
  · intro hA
    rw [exteriorTensorMap_adjoint]
    exact exteriorTensorMap_inverse A (LinearMap.adjoint A) hA.1 hA.2
  · intro hA
    rw [exteriorTensorMap_adjoint, ← exteriorTensorMap_comp, ← exteriorTensorMap_comp, hA]

/-- The full symmetric restriction preserves the four classes as separate forward implications. -/
theorem symmetricTensorMap_classes (A : H →ₗ[ℂ] H) :
    let S := Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H))
    let T := symmetricTensorMap (ι := Fin k) A
    (LinearMap.adjoint A = A → subspaceAdjoint S T = T) ∧
    ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
        (LinearMap.adjoint A).comp A = LinearMap.id) →
      T.comp (subspaceAdjoint S T) = LinearMap.id ∧
        (subspaceAdjoint S T).comp T = LinearMap.id) ∧
    (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
      T.comp (subspaceAdjoint S T) = (subspaceAdjoint S T).comp T) ∧
    (A.IsPositive → subspaceIsPositive S T) := by
  dsimp only
  refine ⟨?_, ?_, ?_, symmetricTensorMap_isPositive k A⟩
  · intro hA
    rw [symmetricTensorMap_adjoint, hA]
  · intro hA
    rw [symmetricTensorMap_adjoint]
    exact symmetricTensorMap_inverse A (LinearMap.adjoint A) hA.1 hA.2
  · intro hA
    rw [symmetricTensorMap_adjoint, ← symmetricTensorMap_comp, ← symmetricTensorMap_comp, hA]

end PiTensorProduct

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorSubspaceOperators
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductNullaryOperators
import ComputationalMathematics.Analysis.TensorProduct.NormalizedFunctoriality

/-!
# Adjoints and positivity of symmetry restrictions

The full product-Hilbert adjoint law restricts to each normalized symmetry span.
Positivity follows from positivity of the repeated-factor map on ambient tensors
and from restricting the same quadratic form to the full symmetry span.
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

set_option backward.isDefEq.respectTransparency false in
/-- The full repeated-factor map has the prescribed adjoint pairing on all ambient tensors. -/
theorem productInner_map_adjoint (A : H →ₗ[ℂ] H)
    (x y : PiTensorProduct ℂ (fun _ : Fin k => H)) :
    productInner (map (fun _ : Fin k => LinearMap.adjoint A) x) y =
      productInner x (map (fun _ : Fin k => A) y) := by
  have h := NumStability.FiniteCoreOperators.tensorAdjoint_map_ordinary A k
  have hp := LinearMap.adjoint_inner_left (map (fun _ : Fin k => A)) y x
  rw [h] at hp
  exact hp

/-- The actual exterior restriction has the restriction of the factor adjoint as its adjoint. -/
theorem exteriorTensorMap_adjoint (A : H →ₗ[ℂ] H) :
    subspaceAdjoint
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H)))
      (exteriorTensorMap A) = exteriorTensorMap (LinearMap.adjoint A) := by
  symm
  apply (eq_subspaceAdjoint_iff _ _ _).mpr
  intro x y
  exact productInner_map_adjoint k A x y

/-- The actual symmetric restriction has the restriction of the factor adjoint as its adjoint. -/
theorem symmetricTensorMap_adjoint (A : H →ₗ[ℂ] H) :
    subspaceAdjoint
      (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H)))
      (symmetricTensorMap A) = symmetricTensorMap (LinearMap.adjoint A) := by
  symm
  apply (eq_subspaceAdjoint_iff _ _ _).mpr
  intro x y
  exact productInner_map_adjoint k A x y

set_option backward.isDefEq.respectTransparency false in
/-- A positive factor gives a positive exterior restriction on every vector of the full span. -/
theorem exteriorTensorMap_isPositive (A : H →ₗ[ℂ] H) (hA : A.IsPositive) :
    subspaceIsPositive
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H)))
      (exteriorTensorMap A) := by
  have h := (NumStability.FiniteCoreOperators.tensorMap_classes_ordinary A k).2.2.2 hA
  apply (subspaceIsPositive_iff _ _).mpr
  exact ⟨h.1.restrict_invariant (map_mem_span_normalizedAlternatingTensor A), fun x => h.2 x⟩

set_option backward.isDefEq.respectTransparency false in
/-- A positive factor gives a positive symmetric restriction on every vector of the full span. -/
theorem symmetricTensorMap_isPositive (A : H →ₗ[ℂ] H) (hA : A.IsPositive) :
    subspaceIsPositive
      (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H)))
      (symmetricTensorMap A) := by
  have h := (NumStability.FiniteCoreOperators.tensorMap_classes_ordinary A k).2.2.2 hA
  apply (subspaceIsPositive_iff _ _).mpr
  exact ⟨h.1.restrict_invariant (map_mem_span_normalizedSymmetricTensor A), fun x => h.2 x⟩

end PiTensorProduct

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductDependentOperators

/-!
# Adjoint and positive maps on finite indexed Hilbert tensors

The adjoint and positivity laws for dependent products specialize to the
Hilbert structure reconstructed from one inner product on the factor space.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The full adjoint identity for the actual indexed factorwise map. -/
theorem tensorAdjoint_map (c : InnerProductSpace.Core ℂ H) (A : ι → (H →ₗ[ℂ] H)) :
    tensorAdjoint c (PiTensorProduct.map A) =
      PiTensorProduct.map (fun i => adjoint c (A i)) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
  let := tensorFiniteDimensional (H := H) (ι := ι)
  dsimp only [tensorAdjoint]
  rw [tensorCore_eq_productInnerCore]
  change LinearMap.adjoint (PiTensorProduct.map A) =
    PiTensorProduct.map (fun i => LinearMap.adjoint (A i))
  exact PiTensorProduct.adjoint_map (M := fun _ : ι => H) A

set_option backward.isDefEq.respectTransparency false in
/-- A positive repeated factor induces a positive map on every tensor vector. -/
theorem tensorIsPositive_power (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H)
    (hA : isPositive c A) : tensorIsPositive c (PiTensorProduct.map (fun _ : ι => A)) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
  let := tensorFiniteDimensional (H := H) (ι := ι)
  dsimp only [tensorIsPositive]
  rw [tensorCore_eq_productInnerCore]
  change A.IsPositive at hA
  change (PiTensorProduct.map (fun _ : ι => A)).IsPositive
  exact PiTensorProduct.isPositive_map (M := fun _ : ι => H) (fun _ => A) (fun _ => hA)

/-- Every finite indexed power preserves the four operator classes separately. -/
theorem tensorMap_classes (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    let P := PiTensorProduct.map (fun _ : ι => A)
    (adjoint c A = A → tensorAdjoint c P = P) ∧
    ((A.comp (adjoint c A) = LinearMap.id ∧ (adjoint c A).comp A = LinearMap.id) →
      (P.comp (tensorAdjoint c P) = LinearMap.id ∧
        (tensorAdjoint c P).comp P = LinearMap.id)) ∧
    (A.comp (adjoint c A) = (adjoint c A).comp A →
      P.comp (tensorAdjoint c P) = (tensorAdjoint c P).comp P) ∧
    (isPositive c A → tensorIsPositive c P) := by
  dsimp only
  refine ⟨?_, ?_, ?_, tensorIsPositive_power c A⟩
  · intro hA
    rw [tensorAdjoint_map, hA]
  · intro hA
    simp only [tensorAdjoint_map, ← PiTensorProduct.map_comp, hA.1, hA.2,
      PiTensorProduct.map_id, and_self]
  · intro hA
    simp only [tensorAdjoint_map, ← PiTensorProduct.map_comp, hA]
end NumStability.FiniteCoreOperators

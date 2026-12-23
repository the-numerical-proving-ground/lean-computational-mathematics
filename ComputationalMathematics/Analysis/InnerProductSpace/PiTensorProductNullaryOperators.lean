/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductNullaryNorm

/-!
# Adjoint and operator classes of the nullary Hilbert unit

The canonical scalar unit fixes the full nullary tensor map and its adjoint
as identity. On its prescribed product core this identity is Hermitian,
two-sided unitary, normal and positive on every vector. The same extracted-core
correspondence identifies these properties with the ordinary product Hilbert
operators, including zero-dimensional factors.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- Identity is its actual core Hilbert adjoint. -/
theorem adjoint_id (c : InnerProductSpace.Core ℂ H) : adjoint c LinearMap.id = LinearMap.id := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  exact LinearMap.adjoint_id

set_option backward.isDefEq.respectTransparency false in
/-- Identity has all four operator properties for the prescribed definite core. -/
theorem identity_classes (c : InnerProductSpace.Core ℂ H) :
    adjoint c LinearMap.id = LinearMap.id ∧
    (LinearMap.id.comp (adjoint c LinearMap.id) = LinearMap.id ∧
      (adjoint c LinearMap.id).comp LinearMap.id = LinearMap.id) ∧
    LinearMap.id.comp (adjoint c LinearMap.id) = (adjoint c LinearMap.id).comp LinearMap.id ∧
    isPositive c LinearMap.id := by
  rw [adjoint_id]
  refine ⟨rfl, ⟨rfl,rfl⟩, rfl, ?_⟩
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  exact LinearMap.isPositive_id

/-- The full nullary tensor adjoint is identity, independently of the factor operator. -/
theorem tensorAdjoint_nullary (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    tensorAdjoint c (PiTensorProduct.map (fun _ : Fin 0 => A)) = LinearMap.id := by
  let := tensorFiniteDimensional (H := H) (ι := Fin 0)
  rw [nullary_tensor_map_eq_id]
  exact adjoint_id (tensorCore c)

/-- The canonical scalar equivalence intertwines both actual nullary operators with scalar identity. -/
theorem tensor_nullary_scalar_actions (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H)
    (x : PiTensorProduct ℂ (fun _ : Fin 0 => H)) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.map (fun _ : Fin 0 => A) x) =
        PiTensorProduct.isEmptyEquiv (Fin 0) x ∧
      PiTensorProduct.isEmptyEquiv (Fin 0)
        (tensorAdjoint c (PiTensorProduct.map (fun _ : Fin 0 => A)) x) =
        PiTensorProduct.isEmptyEquiv (Fin 0) x := by
  rw [tensorAdjoint_nullary, nullary_tensor_map_eq_id]
  exact ⟨rfl,rfl⟩

/-- Every nullary tensor map has all four classes unconditionally on the entire fixed carrier. -/
theorem tensor_nullary_classes (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    let P := PiTensorProduct.map (fun _ : Fin 0 => A)
    tensorAdjoint c P = P ∧
      (P.comp (tensorAdjoint c P) = LinearMap.id ∧
        (tensorAdjoint c P).comp P = LinearMap.id) ∧
      P.comp (tensorAdjoint c P) = (tensorAdjoint c P).comp P ∧
      tensorIsPositive c P := by
  let := tensorFiniteDimensional (H := H) (ι := Fin 0)
  dsimp only
  rw [nullary_tensor_map_eq_id]
  exact identity_classes (tensorCore c)

section Ordinary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The extracted-core full tensor adjoint is the original ordinary product Hilbert adjoint. -/
theorem tensorAdjoint_toCore
    (A : PiTensorProduct ℂ (fun _ : ι => E) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => E)) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => E)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => E)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => E)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : ι => E)
    letI := tensorFiniteDimensional (H := E) (ι := ι)
    tensorAdjoint (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E) A = LinearMap.adjoint A := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => E)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => E)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => E)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => E)
  let := tensorFiniteDimensional (H := E) (ι := ι)
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  have h := adjoint_inner (tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E)) A x y
  rw [tensorCore_toCore_inner] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Extracting the factor core preserves positivity on every ordinary product tensor. -/
theorem tensorIsPositive_toCore
    (A : PiTensorProduct ℂ (fun _ : ι => E) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => E)) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => E)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => E)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => E)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : ι => E)
    letI := tensorFiniteDimensional (H := E) (ι := ι)
    tensorIsPositive (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E) A ↔ A.IsPositive := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => E)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => E)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => E)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => E)
  let := tensorFiniteDimensional (H := E) (ι := ι)
  change (((∀ x y, (tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E)).inner (A x) y =
      (tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E)).inner x (A y)) ∧
      ∀ x, 0 ≤ Complex.re ((tensorCore (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E)).inner (A x) x)) ↔ _)
  rw [tensorCore_toCore_inner]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The full factorwise adjoint law in the original ordinary product Hilbert structure. -/
theorem tensorAdjoint_map_ordinary (A : E →ₗ[ℂ] E) (k : ℕ) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
    letI := tensorFiniteDimensional (H := E) (ι := Fin k)
    LinearMap.adjoint (PiTensorProduct.map (fun _ : Fin k => A)) =
      PiTensorProduct.map (fun _ : Fin k => LinearMap.adjoint A) := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
  let := tensorFiniteDimensional (H := E) (ι := Fin k)
  have h := tensorAdjoint_map (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E) (fun _ : Fin k => A)
  rw [tensorAdjoint_toCore, adjoint_toCore] at h
  exact h
set_option backward.isDefEq.respectTransparency false in
/-- All four separate implications preserve the original ordinary product Hilbert structures. -/
theorem tensorMap_classes_ordinary (A : E →ₗ[ℂ] E) (k : ℕ) :
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
    letI := tensorFiniteDimensional (H := E) (ι := Fin k)
    let P := PiTensorProduct.map (fun _ : Fin k => A)
    (LinearMap.adjoint A = A → LinearMap.adjoint P = P) ∧
      ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
          (LinearMap.adjoint A).comp A = LinearMap.id) →
        (P.comp (LinearMap.adjoint P) = LinearMap.id ∧
          (LinearMap.adjoint P).comp P = LinearMap.id)) ∧
      (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
        P.comp (LinearMap.adjoint P) = (LinearMap.adjoint P).comp P) ∧
      (A.IsPositive → P.IsPositive) := by
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => E)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => E)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => E)
  let := tensorFiniteDimensional (H := E) (ι := Fin k)
  have h := tensorMap_classes (ι := Fin k) (InnerProductSpace.toCore : InnerProductSpace.Core ℂ E) A
  simpa only [adjoint_toCore, tensorAdjoint_toCore, isPositive_toCore, tensorIsPositive_toCore] using h
end Ordinary
end NumStability.FiniteCoreOperators

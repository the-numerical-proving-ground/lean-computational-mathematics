/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PiNonzero
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Nullary tensor eigenvectors

The existing scalar linear equivalence sends every elementary tensor of an
empty family to one. Every factorwise endomorphism is the identity on this
actual quotient, and the generic nonvanishing theorem makes its empty tensor
a nonzero eigenvector with eigenvalue one, independently of the factor spaces.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability
variable {ι K : Type*} [Fintype ι] [IsEmpty ι] [Field K]
variable {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

omit [Fintype ι] in
/-- The actual empty-family tensor quotient is the scalar field, with empty tensor one. -/
theorem nullary_tensor_scalar (u : ∀ i, M i) :
    PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.tprod K u) = (1 : K) :=
  PiTensorProduct.isEmptyEquiv_apply_tprod ι u

omit [Fintype ι] in
/-- The prescribed factorwise endomorphism fixes the entire nullary tensor quotient. -/
theorem nullary_tensor_map_eq_id (A : ∀ i, M i →ₗ[K] M i) :
    PiTensorProduct.map A = LinearMap.id := by
  have hA : A = fun i => LinearMap.id := funext fun i => isEmptyElim i
  rw [hA, PiTensorProduct.map_id]

omit [Fintype ι] in
/-- The scalar linear equivalence intertwines the entire nullary map with scalar identity. -/
theorem nullary_tensor_map_scalar (A : ∀ i, M i →ₗ[K] M i)
    (x : PiTensorProduct K M) :
    PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.map A x) =
      PiTensorProduct.isEmptyEquiv ι x := by
  rw [nullary_tensor_map_eq_id, LinearMap.id_apply]

omit [Fintype ι] in
/-- The inverse scalar equivalence realizes every scalar as a multiple of the empty tensor. -/
theorem nullary_scalar_tensor (r : K) (u : ∀ i, M i) :
    (PiTensorProduct.isEmptyEquiv ι).symm r = r • PiTensorProduct.tprod K u := by
  apply (PiTensorProduct.isEmptyEquiv ι).injective
  simp

/-- The empty scalar product is one. -/
theorem nullary_eigenvalue_product (α : ι → K) : ∏ i, α i = 1 := by simp

/-- The empty tensor is nonzero, including when every potential factor carrier is zero. -/
theorem nullary_tensor_ne_zero (u : ∀ i, M i) : PiTensorProduct.tprod K u ≠ 0 :=
  piTensorProduct_tprod_ne_zero u (fun i => isEmptyElim i)

/-- The actual nullary tensor is an eigenvector of its factorwise map with eigenvalue one. -/
theorem nullary_tensor_hasEigenvector (A : ∀ i, M i →ₗ[K] M i) (u : ∀ i, M i) :
    Module.End.HasEigenvector (PiTensorProduct.map A) 1 (PiTensorProduct.tprod K u) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, nullary_tensor_ne_zero u⟩
  rw [nullary_tensor_map_eq_id, LinearMap.id_apply, one_smul]
end NumStability

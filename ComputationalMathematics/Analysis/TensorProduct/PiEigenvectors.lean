/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PiNonzero
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenpairs of a finite family of tensor factors

The factors may be different vector spaces. The tensor of the supplied
eigenvectors is nonzero and has eigenvalue equal to the product of the
factor eigenvalues. The empty family has the empty tensor as its eigenvector
and its scalar product is one.
-/

set_option autoImplicit false
open scoped BigOperators

namespace NumStability

/-- The prescribed product eigenpair for an indexed tensor product of endomorphisms. -/
theorem piTensorProduct_eigenpair {ι K : Type*} [Fintype ι] [Field K]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (A : ∀ i, M i →ₗ[K] M i) (μ : ι → K) (x : ∀ i, M i)
    (hx : ∀ i, Module.End.HasEigenvector (A i) (μ i) (x i)) :
    Module.End.HasEigenvalue (PiTensorProduct.map A) (∏ i, μ i) ∧
      Module.End.HasEigenvector (PiTensorProduct.map A) (∏ i, μ i)
        (PiTensorProduct.tprod K x) := by
  have h : Module.End.HasEigenvector (PiTensorProduct.map A) (∏ i, μ i)
      (PiTensorProduct.tprod K x) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, piTensorProduct_tprod_ne_zero x (fun i => (hx i).2)⟩
    rw [PiTensorProduct.map_tprod]
    simp_rw [(hx _).apply_eq_smul]
    exact (PiTensorProduct.tprod K).map_smul_univ μ x
  exact ⟨Module.End.hasEigenvalue_of_hasEigenvector h, h⟩

end NumStability

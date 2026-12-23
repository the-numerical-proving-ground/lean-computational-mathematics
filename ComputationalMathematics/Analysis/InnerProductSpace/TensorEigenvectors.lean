/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvectors of tensor products

A finite family of eigenvectors gives an eigenvector of the factorwise tensor
map, with eigenvalue equal to the product of the factor eigenvalues. The
canonical product inner form proves that the elementary tensor is nonzero.
The factors and eigenvalues may repeat, and zero eigenvalues are allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability

variable {ι : Type*} [Fintype ι] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The tensor of nonzero eigenvectors is an eigenvector for the product eigenvalue. -/
theorem piTensorProduct_hasEigenvector (A : ι → (H →ₗ[ℂ] H))
    (α : ι → ℂ) (u : ι → H)
    (hu : ∀ i, Module.End.HasEigenvector (A i) (α i) (u i)) :
    Module.End.HasEigenvector (PiTensorProduct.map A) (∏ i, α i)
      (PiTensorProduct.tprod ℂ u) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [PiTensorProduct.map_tprod]
    simp_rw [(hu _).apply_eq_smul]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ α u
  · let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
    let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
    let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
    let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
    intro hzero
    have hprod : (∏ i, inner ℂ (u i) (u i)) = 0 := by
      rw [← PiTensorProduct.inner_tprod, hzero]
      exact inner_zero_left _
    exact (Finset.prod_ne_zero_iff.mpr
      (fun i _ => inner_self_ne_zero.mpr (hu i).2)) hprod

end NumStability

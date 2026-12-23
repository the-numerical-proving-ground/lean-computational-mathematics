/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import ComputationalMathematics.Analysis.TensorProduct.SymmetricNonvanishing
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorNonvanishing

/-!
# Prescribed normalized eigenvectors of symmetry restrictions

The actual restricted tensor map sends a normalized product of factor eigenvectors to that same product scaled by the product eigenvalue. Nonzero factors give a nonzero symmetric product, while linearly independent factors give a nonzero exterior product. These are literal vectors of the full normalized spans, with no distinct-eigenvalue, basis or operator-class assumption.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
section Algebra
variable [AddCommGroup H] [Module ℂ H]

/-- The full symmetric restriction has the prescribed normalized eigen-equation. -/
theorem symmetricTensorMap_eigen_equation (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (h : ∀ i, A (x i) = α i • x i) :
    symmetricTensorMap A (normalizedSymmetricVector x) = (∏ i, α i) • normalizedSymmetricVector x := by
  apply Subtype.ext
  change map (fun _ : ι => A) (normalizedSymmetricTensor ι H x) =
    (∏ i, α i) • normalizedSymmetricTensor ι H x
  rw [map_normalizedSymmetricTensor]
  rw [show (fun i => A (x i)) = (fun i => α i • x i) from funext h]
  exact (normalizedSymmetricTensor ι H).map_smul_univ α x

/-- The full exterior restriction has the prescribed normalized eigen-equation. -/
theorem exteriorTensorMap_eigen_equation (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (h : ∀ i, A (x i) = α i • x i) :
    exteriorTensorMap A (normalizedExteriorVector x) = (∏ i, α i) • normalizedExteriorVector x := by
  apply Subtype.ext
  change map (fun _ : ι => A) (normalizedAlternatingTensor ι H x) =
    (∏ i, α i) • normalizedAlternatingTensor ι H x
  rw [map_normalizedAlternatingTensor]
  rw [show (fun i => A (x i)) = (fun i => α i • x i) from funext h]
  exact (normalizedAlternatingTensor ι H).toMultilinearMap.map_smul_univ α x

/-- Nonzero factor eigenvectors realize the product eigenvalue by their actual symmetric product. -/
theorem symmetricTensorMap_normalizedEigenvector (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (hx : ∀ i, x i ≠ 0) (h : ∀ i, A (x i) = α i • x i) :
    normalizedSymmetricVector x ≠ 0 ∧
      symmetricTensorMap A (normalizedSymmetricVector x) = (∏ i, α i) • normalizedSymmetricVector x := by
  refine ⟨?_,symmetricTensorMap_eigen_equation A α x h⟩
  intro hzero
  exact normalizedSymmetricTensor_ne_zero x hx (congrArg Subtype.val hzero)

end Algebra

section Hilbert
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Independent factor eigenvectors realize the product eigenvalue by their actual wedge. -/
theorem exteriorTensorMap_normalizedEigenvector (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (hx : LinearIndependent ℂ x) (h : ∀ i, A (x i) = α i • x i) :
    normalizedExteriorVector x ≠ 0 ∧
      exteriorTensorMap A (normalizedExteriorVector x) = (∏ i, α i) • normalizedExteriorVector x := by
  refine ⟨?_,exteriorTensorMap_eigen_equation A α x h⟩
  intro hzero
  exact normalizedAlternatingTensor_ne_zero x hx (congrArg Subtype.val hzero)
end Hilbert
end PiTensorProduct

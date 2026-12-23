/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.ComplexEigenvalues
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerMatrix
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import ComputationalMathematics.Analysis.Matrix.PermanentTriangularFibers
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Ring

/-!
# Traces of the actual exterior and symmetric restrictions

In triangular orthonormal coordinates, the diagonal entries of the exterior and symmetric restrictions are the products selected by strict and nondecreasing label tuples. The determinant and permanent pairing formulas give these entries with the prescribed normalizations. Summing them computes the ordinary traces for every operator, including nondiagonalizable operators and zero-dimensional spaces.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace PiTensorProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n : ℕ}
variable (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace
private local instance : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  NumStability.FiniteCoreOperators.tensorFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
/-- The exterior diagonal entry is the strict product of the factor diagonal entries. -/
theorem inner_exteriorTensorMap_basis_diag (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (hA : (LinearMap.toMatrix q.toBasis q.toBasis A).BlockTriangular id)
    (I : {f : Fin k → Fin n // StrictMono f}) :
    inner ℂ (exteriorTensorOrthonormalBasis q k I)
      (exteriorTensorMap A (exteriorTensorOrthonormalBasis q k I)) =
      ∏ j, LinearMap.toMatrix q.toBasis q.toBasis A (I.val j) (I.val j) := by
  rw [← toMatrix_orthonormalBasis_apply, toMatrix_exteriorTensorMap]
  apply Matrix.det_of_isUpperTriangular
  intro i j hji
  exact hA (I.prop hji)

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric multiplicity normalization cancels precisely the label-preserving terms. -/
theorem inner_symmetricTensorMap_basis_diag (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (hA : (LinearMap.toMatrix q.toBasis q.toBasis A).BlockTriangular id)
    (I : {f : Fin k → Fin n // Monotone f}) :
    inner ℂ (symmetricTensorOrthonormalBasis q k I)
      (symmetricTensorMap A (symmetricTensorOrthonormalBasis q k I)) =
      ∏ j, LinearMap.toMatrix q.toBasis q.toBasis A (I.val j) (I.val j) := by
  classical
  rw [← toMatrix_orthonormalBasis_apply, toMatrix_symmetricTensorMap]
  let M := LinearMap.toMatrix q.toBasis q.toBasis A
  let multiplicity := tupleMultiplicity k I.val
  change (Real.sqrt ((multiplicity * multiplicity : ℕ) : ℝ) : ℂ)⁻¹ *
    Matrix.permanent (fun i j => M (I.val i) (I.val j)) = _
  rw [Matrix.permanent_submatrix_eq_multiplicity_mul_diag _ hA I.val]
  have hm : 0 < multiplicity := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  have hr : Real.sqrt ((multiplicity * multiplicity : ℕ) : ℝ) = (multiplicity : ℝ) := by
    rw [Nat.cast_mul, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg _)]
  change (Real.sqrt ((multiplicity * multiplicity : ℕ) : ℝ) : ℂ)⁻¹ *
    ((multiplicity : ℂ) * ∏ j, M (I.val j) (I.val j)) = _
  rw [hr, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Trace of the full exterior restriction in any triangular orthonormal basis. -/
theorem trace_exteriorTensorMap_of_triangular (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (hA : (LinearMap.toMatrix q.toBasis q.toBasis A).BlockTriangular id) :
    LinearMap.trace ℂ _ (exteriorTensorMap (ι := Fin k) A) =
      ∑ I : {f : Fin k → Fin n // StrictMono f},
        ∏ j, LinearMap.toMatrix q.toBasis q.toBasis A (I.val j) (I.val j) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (exteriorTensorOrthonormalBasis q k)]
  exact Finset.sum_congr rfl (fun I _ => inner_exteriorTensorMap_basis_diag k A q hA I)

set_option backward.isDefEq.respectTransparency false in
/-- Trace of the full symmetric restriction counts each nondecreasing tuple once. -/
theorem trace_symmetricTensorMap_of_triangular (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (hA : (LinearMap.toMatrix q.toBasis q.toBasis A).BlockTriangular id) :
    LinearMap.trace ℂ _ (symmetricTensorMap (ι := Fin k) A) =
      ∑ I : {f : Fin k → Fin n // Monotone f},
        ∏ j, LinearMap.toMatrix q.toBasis q.toBasis A (I.val j) (I.val j) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (symmetricTensorOrthonormalBasis q k)]
  exact Finset.sum_congr rfl (fun I _ => inner_symmetricTensorMap_basis_diag k A q hA I)

set_option backward.isDefEq.respectTransparency false in
/-- The exterior trace is the strict-index sum in the complete characteristic-root list. -/
theorem trace_exteriorTensorMap_eq_sum_eigenvalue_products (A : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ _ (exteriorTensorMap (ι := Fin k) A) =
      ∑ I : {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f},
        ∏ j, NumStability.complexEigenvalues A (I.val j) := by
  exact trace_exteriorTensorMap_of_triangular k A (NumStability.complexSchurBasis A)
    (NumStability.complexSchurBasis_triangular A)

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric trace is the nondecreasing sum in the complete characteristic-root list. -/
theorem trace_symmetricTensorMap_eq_sum_eigenvalue_products (A : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ _ (symmetricTensorMap (ι := Fin k) A) =
      ∑ I : {f : Fin k → Fin (Module.finrank ℂ H) // Monotone f},
        ∏ j, NumStability.complexEigenvalues A (I.val j) := by
  exact trace_symmetricTensorMap_of_triangular k A (NumStability.complexSchurBasis A)
    (NumStability.complexSchurBasis_triangular A)

end PiTensorProduct

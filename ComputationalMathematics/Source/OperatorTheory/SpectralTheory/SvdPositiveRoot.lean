/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SingularBases
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SvdPositiveRootSpec

/-! # Svd Positive Root -/

set_option autoImplicit false
open scoped Matrix
universe u

namespace NumStability.OperatorTheory

theorem fullOrthonormalSingularValueDecompositionPositiveRoot :
    Specifications.fullOrthonormalSingularValueDecompositionPositiveRoot.{u} := by
  classical
  intro H _ _ _ A
  let e := stdOrthonormalBasis ℂ H
  obtain ⟨q, w, hcoeff⟩ := exists_orthonormalBases_inner_eq_singularValue A
  refine ⟨q, w, ?_, ?_, ?_⟩
  · simpa only [LinearMap.toMatrix_id_eq_basis_toMatrix] using!
      e.toMatrix_orthonormalBasis_mem_unitary w
  · simpa only [LinearMap.toMatrix_id_eq_basis_toMatrix] using!
      e.toMatrix_orthonormalBasis_mem_unitary q
  · change (LinearMap.toMatrix w.toBasis e.toBasis LinearMap.id)ᴴ *
      LinearMap.toMatrix e.toBasis e.toBasis A *
      LinearMap.toMatrix q.toBasis e.toBasis LinearMap.id = _
    rw [← LinearMap.toMatrix_adjoint w e,
      ← LinearMap.toMatrix_comp e.toBasis e.toBasis w.toBasis,
      ← LinearMap.toMatrix_comp q.toBasis e.toBasis w.toBasis]
    simp only [LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.comp_id]
    ext i j
    rw [LinearMap.toMatrix_apply, w.coe_toBasis_repr_apply, w.repr_apply_apply]
    by_cases hij : i = j
    · subst j
      simpa only [positiveSquareRoot_adjoint_comp_self, linearMapSingularValue,
        Matrix.diagonal_apply, ite_eq_left rfl] using! hcoeff i i
    · simpa only [positiveSquareRoot_adjoint_comp_self, linearMapSingularValue,
        Matrix.diagonal_apply, ite_eq_right hij] using! hcoeff i j

end NumStability.OperatorTheory

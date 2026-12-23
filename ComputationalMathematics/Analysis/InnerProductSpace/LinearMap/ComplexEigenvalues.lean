/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.LinearOperators.Triangularization
import ComputationalMathematics.Analysis.InnerProductSpace.GramSchmidt.Triangularization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Roots

/-!
# Complete complex eigenvalue lists from Schur coordinates

Every finite-dimensional complex operator has an orthonormal triangular basis. Fixing one such basis gives a complete eigenvalue list whose multiset is exactly the characteristic-polynomial roots, including algebraic multiplicities and zero roots. The construction applies to arbitrary operators and to the zero-dimensional space.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Every complex operator admits complete orthonormal upper-triangular coordinates. -/
theorem exists_upperTriangular_orthonormalBasis (A : H →ₗ[ℂ] H) :
    ∃ q : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H,
      (LinearMap.toMatrix q.toBasis q.toBasis A).BlockTriangular id := by
  obtain ⟨b,hb⟩ := exists_blockTriangular_toMatrix_of_finrank (K := ℂ)
    (Module.finrank ℂ H) rfl A
  obtain ⟨q,hq⟩ := exists_common_upperTriangular_orthonormalBasis_of_basis b
    (fun _ : Unit => A) (fun _ => hb)
  exact ⟨q,hq ()⟩

/-- A fixed complete Schur basis, constructed for the given operator. -/
def complexSchurBasis (A : H →ₗ[ℂ] H) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  (exists_upperTriangular_orthonormalBasis A).choose

/-- The chosen basis is triangular for that same operator. -/
theorem complexSchurBasis_triangular (A : H →ₗ[ℂ] H) :
    (LinearMap.toMatrix (complexSchurBasis A).toBasis (complexSchurBasis A).toBasis A).BlockTriangular id :=
  (exists_upperTriangular_orthonormalBasis A).choose_spec

/-- A complete eigenvalue enumeration; its order has no spectral significance. -/
def complexEigenvalues (A : H →ₗ[ℂ] H) : Fin (Module.finrank ℂ H) → ℂ :=
  fun i => LinearMap.toMatrix (complexSchurBasis A).toBasis (complexSchurBasis A).toBasis A i i

/-- The entire fixed list is the actual characteristic-root multiset with algebraic multiplicity. -/
theorem complexEigenvalues_multiset (A : H →ₗ[ℂ] H) :
    Finset.univ.val.map (complexEigenvalues A) = A.charpoly.roots := by
  symm
  rw [←LinearMap.charpoly_toMatrix A (complexSchurBasis A).toBasis,
    Matrix.charpoly_of_isUpperTriangular _ (complexSchurBasis_triangular A),
    Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map,complexEigenvalues] using!
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (complexEigenvalues A))

/-- Every entry of the zero operator's complete list is zero, without choosing a nonzero vector. -/
@[simp] theorem complexEigenvalues_zero (i : Fin (Module.finrank ℂ H)) :
    complexEigenvalues (0 : H →ₗ[ℂ] H) i = 0 := by
  simp [complexEigenvalues]

/-- Every entry of the identity operator's complete list is one. -/
@[simp] theorem complexEigenvalues_id (i : Fin (Module.finrank ℂ H)) :
    complexEigenvalues (LinearMap.id : H →ₗ[ℂ] H) i = 1 := by
  simp only [complexEigenvalues,LinearMap.toMatrix_id,Matrix.one_apply_eq]

end NumStability

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ComplexCoordinateOperations
import ComputationalMathematics.Analysis.InnerProductSpace.SchurCoordinateTransport

/-! # Matrices of orthonormal bases and operators -/

set_option autoImplicit false
noncomputable section

open scoped Matrix

namespace NumStability.SchurCoordinates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- The columns of `Y` in the reference basis `E`. -/
def basisColumns (E Y : OrthonormalBasis (Fin n) ℂ H) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => E.repr (Y j) i

/-- The matrix of `A` in the orthonormal basis `E`. -/
def operatorMatrix (E : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix E.toBasis E.toBasis A

/-- Conjugation with a matrix on the left and its conjugate transpose on the right. -/
def matrixConjugation (Q T : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Q * T * Q.conjTranspose

theorem basisColumns_mem_unitary (E Y : OrthonormalBasis (Fin n) ℂ H) :
    basisColumns E Y ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  E.toMatrix_orthonormalBasis_mem_unitary Y

theorem basisColumns_apply (E Y : OrthonormalBasis (Fin n) ℂ H) (i j : Fin n) :
    basisColumns E Y i j = inner ℂ (E i) (Y j) :=
  E.repr_apply_apply _ _

theorem operatorMatrix_apply (E : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H)
    (i j : Fin n) : operatorMatrix E A i j = inner ℂ (E i) (A (E j)) := by
  rw [operatorMatrix, LinearMap.toMatrix_apply, E.coe_toBasis_repr_apply, E.repr_apply_apply]
  rfl

theorem operatorMatrix_eq_matrixConjugation (E Y : OrthonormalBasis (Fin n) ℂ H)
    (A : H →ₗ[ℂ] H) :
    operatorMatrix E A = matrixConjugation (basisColumns E Y) (operatorMatrix Y A) := by
  obtain ⟨Q, T, hQ, rfl, _, htransport⟩ := orthonormalBasis_unitary_matrix_transport E Y A
  have hcolumns : (Q : Matrix (Fin n) (Fin n) ℂ) = basisColumns E Y := Matrix.ext hQ
  simpa only [operatorMatrix, matrixConjugation, hcolumns] using htransport

end NumStability.SchurCoordinates

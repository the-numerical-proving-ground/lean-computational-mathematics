/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Operator matrices in two orthonormal bases -/

set_option autoImplicit false

open scoped Matrix

namespace NumStability

/-- The unitary matrix with columns given by the new basis in the old coordinates
transports the actual matrices of a single operator. Both entry formulas use the
complex inner product with the coordinate vector in the conjugate-linear slot. -/
theorem orthonormalBasis_unitary_matrix_transport {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (E Y : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H) :
    ∃ (Q : Matrix.unitaryGroup (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j : Fin n, (Q : Matrix (Fin n) (Fin n) ℂ) i j = E.repr (Y j) i) ∧
      T = LinearMap.toMatrix Y.toBasis Y.toBasis A ∧
      (∀ i j : Fin n, E.repr (Y j) i = inner ℂ (E i) (Y j) ∧
        T i j = Y.repr (A (Y j)) i ∧ Y.repr (A (Y j)) i = inner ℂ (Y i) (A (Y j))) ∧
      LinearMap.toMatrix E.toBasis E.toBasis A =
        (Q : Matrix (Fin n) (Fin n) ℂ) * T * (Q : Matrix (Fin n) (Fin n) ℂ).conjTranspose := by
  let Q : Matrix (Fin n) (Fin n) ℂ := E.toBasis.toMatrix Y
  have hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ := E.toMatrix_orthonormalBasis_mem_unitary Y
  refine ⟨⟨Q, hQ⟩, LinearMap.toMatrix Y.toBasis Y.toBasis A, fun _ _ => rfl, rfl, ?_, ?_⟩
  · intro i j
    refine ⟨E.repr_apply_apply _ _, ?_, Y.repr_apply_apply _ _⟩
    rw [LinearMap.toMatrix_apply]
    exact Y.coe_toBasis_repr_apply _ _
  · change LinearMap.toMatrix E.toBasis E.toBasis A = Q * _ * Qᴴ
    have hback : Y.toBasis.toMatrix E = Qᴴ := by
      have hunitary : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
      calc
        Y.toBasis.toMatrix E = Y.toBasis.toMatrix E * (Q * Qᴴ) := by rw [hunitary, Matrix.mul_one]
        _ = (Y.toBasis.toMatrix E * Q) * Qᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Qᴴ := by
          change (Y.toBasis.toMatrix E.toBasis * E.toBasis.toMatrix Y.toBasis) * _ = _
          rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_mul]
    rw [← hback]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      E.toBasis Y.toBasis E.toBasis Y.toBasis A).symm

end NumStability

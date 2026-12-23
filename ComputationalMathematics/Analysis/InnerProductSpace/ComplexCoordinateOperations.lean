/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Concrete scalar and matrix operations used in orthonormal coordinates -/

set_option autoImplicit false
open scoped Matrix

namespace NumStability.SchurCoordinates

/-- The extended-norm interface uses the given additive commutative monoid on `H`. -/
theorem enormed_add_monoid_matches (H : Type*) [NormedAddCommGroup H] :
    let normed : ENormedAddCommMonoid H := NormedAddCommGroup.toENormedAddCommMonoid
    normed.toAddCommMonoid = (inferInstance : AddCommMonoid H) :=
  rfl

/-- The matrix semiring uses the ordinary matrix product and identity. -/
theorem matrix_semiring_operations (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    let m : Monoid (Matrix (Fin n) (Fin n) ℂ) :=
      (Matrix.semiring : Semiring (Matrix (Fin n) (Fin n) ℂ)).toMonoid
    m.mul A B = A * B ∧ m.one = 1 :=
  ⟨rfl, rfl⟩

/-- Both unitary equations use the ordinary product and conjugate transpose. -/
theorem unitary_products (n : ℕ) (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    let A : Matrix (Fin n) (Fin n) ℂ := Q
    A * Aᴴ = 1 ∧ Aᴴ * A = 1 :=
  ⟨Matrix.mem_unitaryGroup_iff.mp Q.prop, Matrix.mem_unitaryGroup_iff'.mp Q.prop⟩

end NumStability.SchurCoordinates

namespace NumStability.SpectralCoordinates

/-- The explicit complex scalar shortcuts are the projections of the same ring. -/
theorem complexScalarRingProjections :
    Complex.instRing = Complex.commRing.toRing ∧
    Complex.instCommSemiring = Complex.commRing.toCommSemiring ∧
    Complex.instSemiring = Complex.instCommSemiring.toSemiring ∧
    Complex.instSemiring = Complex.instRing.toSemiring :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The scalar twist in finite complex adjoints is conjugation. -/
theorem complexStarRingEnd_apply (z : ℂ) : starRingEnd ℂ z = Complex.mk z.re (-z.im) :=
  rfl

end NumStability.SpectralCoordinates

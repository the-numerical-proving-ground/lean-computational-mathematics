/-
SPDX-License-Identifier: MIT
-/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Permanent under scalar maps and conjugate transpose

Applying a semiring homomorphism entrywise commutes with the full permanent
sum. Combining this fact with transpose invariance identifies the permanent
of a conjugate transpose with the star of the original permanent.
-/

set_option autoImplicit false
open scoped BigOperators Matrix
namespace Matrix
variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [CommSemiring S]

/-- Scalar semiring homomorphisms preserve the complete permanent sum. -/
theorem permanent_map (A : Matrix n n R) (f : R →+* S) :
    permanent (A.map f) = f (permanent A) := by
  simp [permanent]

/-- Conjugate transposition conjugates the permanent. -/
@[simp] theorem permanent_conjTranspose [StarRing R] (A : Matrix n n R) :
    permanent Aᴴ = star (permanent A) :=
  (permanent_map Aᵀ (starRingEnd R)).trans (congrArg star (permanent_transpose A))

end Matrix

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.Conjugation

/-!
# Conjugation between bilinear and conjugate-bilinear functionals

Whole-value conjugation is an invertible star-semilinear correspondence between
separately star-semilinear functionals and bilinear functionals. Both directions
use the existing semilinear postcomposition operation on actual map spaces.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.MultilinearForms

variable {R M N : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Invertible whole-value conjugation, with inverse again whole-value conjugation. -/
def conjugateBilinearEquiv :
    (M →ₛₗ[starRingEnd R] N →ₛₗ[starRingEnd R] R) ≃ₛₗ[starRingEnd R]
      (M →ₗ[R] N →ₗ[R] R) :=
  { conjugateBilinear with
    invFun := fun B => B.compr₂ₛₗ (starLinearEquiv R).toLinearMap
    left_inv := by intro B; ext x y; exact star_star (B x y)
    right_inv := by intro B; ext x y; exact star_star (B x y) }

@[simp]
theorem conjugateBilinearEquiv_apply
    (B : M →ₛₗ[starRingEnd R] N →ₛₗ[starRingEnd R] R) (x : M) (y : N) :
    conjugateBilinearEquiv B x y = star (B x y) := rfl

@[simp]
theorem conjugateBilinearEquiv_symm_apply
    (B : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    conjugateBilinearEquiv.symm B x y = star (B x y) := rfl

end NumStability.MultilinearForms

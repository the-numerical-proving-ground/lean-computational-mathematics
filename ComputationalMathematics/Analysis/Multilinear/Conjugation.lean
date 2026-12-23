/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Conjugating a conjugate-bilinear functional

Whole-value conjugation changes both conjugate-linear evaluation slots into
linear slots. The correspondence itself is conjugate-linear in the functional.
This bundles the existing semilinear postcomposition API without introducing
a new functional carrier or any inner-product hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.MultilinearForms

variable {R M N : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Whole-value conjugation as a conjugate-linear map between the actual map spaces. -/
def conjugateBilinear :
    (M →ₛₗ[starRingEnd R] N →ₛₗ[starRingEnd R] R) →ₛₗ[starRingEnd R]
      (M →ₗ[R] N →ₗ[R] R) where
  toFun B := B.compr₂ₛₗ (starLinearEquiv R).toLinearMap
  map_add' B C := by ext x y; simp
  map_smul' a B := by ext x y; simp [LinearMap.smul_apply, starRingEnd_apply]

@[simp]
theorem conjugateBilinear_apply
    (B : M →ₛₗ[starRingEnd R] N →ₛₗ[starRingEnd R] R) (x : M) (y : N) :
    conjugateBilinear B x y = star (B x y) := rfl

end NumStability.MultilinearForms

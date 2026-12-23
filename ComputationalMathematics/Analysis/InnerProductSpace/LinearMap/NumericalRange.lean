/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Numerical range of a complex linear operator

The numerical range is the set of values of the operator's quadratic form on
the unit sphere.
-/

set_option autoImplicit false

namespace LinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex numerical range, also called the field of values. -/
def numericalRange (A : H →ₗ[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

end LinearMap

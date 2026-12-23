/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Positive Invertible specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Strict positivity and invertibility for positive operators in finite dimension. -/
def positiveInvertible : Prop :=
  ∀ (H : Type u)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A : H →ₗ[ℂ] H),
    A.IsPositive →
      ((∀ x : H, x ≠ 0 → 0 < (inner ℂ x (A x)).re) ↔
        ∃ B : H →ₗ[ℂ] H,
          A.comp B = LinearMap.id ∧ B.comp A = LinearMap.id)

end NumStability.OperatorTheory.Specifications

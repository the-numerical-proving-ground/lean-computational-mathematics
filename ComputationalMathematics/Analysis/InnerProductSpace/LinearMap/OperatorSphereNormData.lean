/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The unit-sphere norm and adjoint pairing of a complex endomorphism

The pairing and norm sets use the original vector operations and inner
product. They are defined for linear endomorphisms of the original space.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.OperatorSphereNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The defining pairing of an adjoint on the original space. -/
def isPairedAdjoint (A B : H →ₗ[ℂ] H) : Prop :=
  ∀ x y : H, inner ℂ (B x) y = inner ℂ x (A y)

/-- The endomorphism commutes pointwise with its paired adjoint. -/
def commutesWithPairedAdjoint (A : H →ₗ[ℂ] H) : Prop :=
  ∃ B : H →ₗ[ℂ] H, isPairedAdjoint A B ∧ ∀ x : H, A (B x) = B (A x)

/-- The image norms of all original unit vectors. -/
def unitImageNorms (A : H →ₗ[ℂ] H) : Set ℝ :=
  {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖A x‖}

/-- The supremum of the image norms on the original unit sphere. -/
def unitSphereNorm (A : H →ₗ[ℂ] H) : ℝ :=
  sSup (unitImageNorms A)

end NumStability.OperatorSphereNorm

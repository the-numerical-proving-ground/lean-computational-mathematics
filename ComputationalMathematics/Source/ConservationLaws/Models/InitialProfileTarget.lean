/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.InitialProfileModel

/-!
# Initial Profile Target

Equality to the prescribed initial profile means pointwise equality at each
real spatial position on the infinite line. This target does not assert
existence, uniqueness, regularity, or satisfaction of an evolution equation.
-/

namespace NumStability.ConservationLaws

/-- The source's pointwise initial-data condition and its function form. -/
def initialProfileTarget : Prop :=
  ∀ (field : ℝ → ℝ → ℝ) (initial : ℝ → ℝ) (initialTime : ℝ),
    HasInitialProfile field initial initialTime ↔
      ∀ x : ℝ, field x initialTime = initial x

end NumStability.ConservationLaws

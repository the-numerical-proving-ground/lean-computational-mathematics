/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.FiniteDirectSumSpec

/-! # Finite Direct Sum -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem finiteDirectSum : Specifications.finiteDirectSum.{u} := by
  constructor
  · intro k _ V _ _ _
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro k _ H _ _ _
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun x y => PiLp.inner_apply x y⟩

end NumStability.OperatorTheory

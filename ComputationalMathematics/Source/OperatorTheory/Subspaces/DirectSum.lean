/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.DirectSumSpec

/-! # Direct Sum -/

set_option autoImplicit false
universe u v

namespace NumStability.OperatorTheory

theorem directSum : Specifications.directSum.{u, v} := by
  constructor
  · intro U V _ _ _ _ _ _
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro H K _ _ _ _ _ _
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, WithLp.prod_inner_apply⟩

end NumStability.OperatorTheory

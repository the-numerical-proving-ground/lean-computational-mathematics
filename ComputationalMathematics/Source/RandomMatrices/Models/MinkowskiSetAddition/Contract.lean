import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Minkowski Set Addition specification

Source-correspondence contract for the Minkowski sum of two sets.
-/

open Set
open scoped Pointwise

namespace NumStability.HDP.Contract

/--  the
Minkowski sum consists exactly of sums of one point from each input set.
The additive formulation applies in particular to subsets of `ℝⁿ`. -/
theorem minkowski_set_addition
    {E : Type*} [Add E] (A B : Set E) :
    A + B = {x | ∃ a ∈ A, ∃ b ∈ B, a + b = x} := by
  ext x
  simp only [Set.mem_add, Set.mem_setOf_eq]

end NumStability.HDP.Contract

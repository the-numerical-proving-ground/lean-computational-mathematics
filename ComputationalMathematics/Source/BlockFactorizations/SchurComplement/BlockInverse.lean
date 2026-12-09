import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Inverse

This module formalizes the statements for

-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/-- block inverse formula around an invertible leading block.
    This is the standard inverse formula expressed in terms of the Schur
    complement `D - C A^{-1} B`. -/
theorem block_inverse
    {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing α]
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α)
    [Invertible A] [Invertible (D - C * ⅟A * B)]
    [Invertible (Matrix.fromBlocks A B C D)] :
    ⅟(Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks
        (⅟A + ⅟A * B * ⅟(D - C * ⅟A * B) * C * ⅟A)
        (-(⅟A * B * ⅟(D - C * ⅟A * B)))
        (-(⅟(D - C * ⅟A * B) * C * ⅟A))
        (⅟(D - C * ⅟A * B)) := by
  simpa using Matrix.invOf_fromBlocks₁₁_eq A B C D

end NumStability

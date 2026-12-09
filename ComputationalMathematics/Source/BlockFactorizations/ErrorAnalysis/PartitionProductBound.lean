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
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.PartitionNormBound

/-!
# Partition Product Bound

This module formalizes the statements for

-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/-- partition display.
    This is the same four-block partition as, with the additional
    source assumption that the leading block is nonsingular.  The nonsingularity
    is recorded as an `Invertible` hypothesis for downstream Schur-complement
    and condition-number work; the display itself is again `fromBlocks`. -/
theorem blockLUPartition {r s α : Type*}
    [Fintype r] [DecidableEq r] [Semiring α]
    (A : Matrix (r ⊕ s) (r ⊕ s) α) [Invertible A.toBlocks₁₁] :
    A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
  exact blockPartitionPartition A

end NumStability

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
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.DiagonalDominance

/-!
# Positive Definiteness Counterexample

This module formalizes the statements for

-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/-- The scalar-block witness for:
    `[[1, -1], [-1, 1]]`.  It is symmetric with positive diagonal and is
    row block diagonally dominant for one-by-one scalar blocks, but is not SPD. -/
def counterexample_matrix : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then 1 else -1

/-- the counterexample matrix is symmetric. -/
theorem blockLUSchurStepCounterexample_symmetric :
    ∀ i j : Fin 2,
      counterexample_matrix i j =
        counterexample_matrix j i := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [counterexample_matrix]

/-- the counterexample matrix has positive diagonal entries. -/
theorem counterexample_positive_diagonal :
    ∀ i : Fin 2, 0 < counterexample_matrix i i := by
  intro i
  fin_cases i <;> norm_num [counterexample_matrix]

/-- as one-by-one scalar blocks, the counterexample is row
    block diagonally dominant.  The block-norm table is `|Aᵢⱼ|`, and the diagonal
    inverse-norm reciprocal is `1` on each scalar diagonal block. -/
theorem counterexample_row_block_diag_dom :
    IsBlockDiagDomRow 2
      (fun i j : Fin 2 => |counterexample_matrix i j|)
      (fun _ : Fin 2 => 1) := by
  intro i
  fin_cases i <;>
    norm_num [counterexample_matrix]

/-- The same witness is singular. This is a small source-audit
    check for the theorem: nonstrict block diagonal dominance with positive
    scalar diagonal blocks does not by itself supply the nonsingularity
    hypothesis used by the block-LU existence theorem. -/
theorem counterexample_singular :
    Matrix.det (counterexample_matrix :
      Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [Matrix.det_fin_two]
  simp [counterexample_matrix]

/-- the counterexample is not positive definite. The vector
    `(1,1)` is nonzero and has quadratic form zero. -/
theorem counterexample_not_spd :
    ¬ IsSymPosDef 2 counterexample_matrix := by
  intro hSPD
  let x : Fin 2 → ℝ := fun _ => 1
  have hx : ∃ i : Fin 2, x i ≠ 0 := by
    refine ⟨0, ?_⟩
    simp [x]
  have hpos := hSPD.2 x hx
  have hzero :
      (∑ i : Fin 2, ∑ j : Fin 2,
        x i * counterexample_matrix i j * x j) = 0 := by
    norm_num [x, counterexample_matrix]
  linarith

/-- a symmetric matrix
    with positive diagonal entries and row block diagonal dominance need not be
    positive definite.  The witness is the scalar-block matrix
    `[[1, -1], [-1, 1]]`. -/
theorem blockLUSchurStepCounterexample :
    (∀ i j : Fin 2,
      counterexample_matrix i j =
        counterexample_matrix j i) ∧
    (∀ i : Fin 2, 0 < counterexample_matrix i i) ∧
    IsBlockDiagDomRow 2
      (fun i j : Fin 2 => |counterexample_matrix i j|)
      (fun _ : Fin 2 => 1) ∧
    ¬ IsSymPosDef 2 counterexample_matrix :=
  ⟨blockLUSchurStepCounterexample_symmetric,
    counterexample_positive_diagonal,
    counterexample_row_block_diag_dom,
    counterexample_not_spd⟩

end NumStability

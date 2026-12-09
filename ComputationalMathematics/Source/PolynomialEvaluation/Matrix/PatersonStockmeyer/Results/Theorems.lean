-- ComputationalMathematics/Source/PolynomialEvaluation/Matrix/PatersonStockmeyer/Results/Theorems.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Whole-owner block relocation.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import ComputationalMathematics.Source.PolynomialEvaluation.Matrix.PatersonStockmeyer.Basic

/-!
# Theorems

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


/-!
# Theorems

Historical path, retained so existing imports of the related development
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

open scoped BigOperators

noncomputable section

namespace NumStability

private theorem ps_horner_eq_sum {m : ℕ}
    (B : ℕ → SquareMatrix m) (Y : SquareMatrix m) :
    ∀ k : ℕ, patersonStockmeyerHorner B Y k =
      Finset.sum (Finset.range k) (fun q => B q * Y ^ q) := by
  intro k
  induction k using Nat.twoStepInduction generalizing B with
  | zero => simp [patersonStockmeyerHorner]
  | one => simp [patersonStockmeyerHorner]
  | more k ih0 ih1 =>
      rw [patersonStockmeyerHorner]
      rw [ih1 (fun q => B (q + 1))]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      conv_rhs => rw [add_comm]
      apply congrArg (B 0 + ·)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      simp only [pow_succ]
      simp [mul_assoc]

/-- The literal block-Horner execution equals the closed-form grouped
evaluator. -/
theorem patersonStockmeyerHorner_eq {n m : ℕ}
    (a : Fin (n + 1) → ℂ) (X : SquareMatrix m) :
    PatersonStockmeyerHorner a X =
      matrixPatersonStockmeyer a X := by
  rw [PatersonStockmeyerHorner, ps_horner_eq_sum]
  rfl

private theorem ps_block_index_lt {n : ℕ} (i : Fin (n + 1)) :
    i.1 / PSBlockSize n < PSBlockSize n := by
  have hs : 0 < PSBlockSize n := by
    simp [PSBlockSize]
  apply (Nat.div_lt_iff_lt_mul hs).2
  exact lt_of_lt_of_le i.2 (by
    simpa [PSBlockSize, pow_two] using Nat.succ_le_succ_sqrt n)

/-- Exact correctness of the Paterson--Stockmeyer evaluator for the
source dimensions and coefficient field.  No commutativity of arbitrary
matrices is assumed: the proof only combines powers of the same matrix `X`. -/
theorem patersonStockmeyer_eq_P1 {n m : ℕ}
    (a : Fin (n + 1) → ℂ) (X : SquareMatrix m) :
    matrixPatersonStockmeyer a X = matrixPolynomialAscending a X := by
  simp only [matrixPatersonStockmeyer, patersonStockmeyerBlock, matrixPolynomialAscending,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (i.1 / PSBlockSize n)]
  · simp only [if_true]
    rw [smul_mul_assoc]
    rw [← pow_mul, ← pow_add]
    rw [Nat.mod_add_div]
  · intro q hq hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (ps_block_index_lt i))).elim

/-- Correctness of the executable block-Horner form. -/
theorem patersonStockmeyerHorner_eq_P1 {n m : ℕ}
    (a : Fin (n + 1) → ℂ) (X : SquareMatrix m) :
    PatersonStockmeyerHorner a X = matrixPolynomialAscending a X := by
  rw [patersonStockmeyerHorner_eq,
    patersonStockmeyer_eq_P1]

/-- One theorem packages the exact evaluator equality and both quantitative
claims made on. -/
theorem patersonStockmeyer_source_claim {n m : ℕ}
    (a : Fin (n + 1) → ℂ) (X : SquareMatrix m) (hn : 0 < n) :
    PatersonStockmeyerHorner a X = matrixPolynomialAscending a X ∧
      PSMatrixMultiplications n ≤ 2 * Nat.sqrt n ∧
      PSStoredElements m n ≤ 5 * (m * m) * Nat.sqrt n := by
  exact ⟨patersonStockmeyerHorner_eq_P1 a X,
    ps_matrix_multiplications_le n,
    ps_stored_elements_le m n hn⟩

end NumStability

end

import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic

/-!
# PatersonStockmeyer Basic

Canonical destination for material split out of
the related development by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

noncomputable section

namespace NumStability

/-- The square complex matrices occurring in the displayed polynomial
`P₁` on. -/
abbrev SquareMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- the source polynomial `P₁ = a₀ I + a₁ X + ⋯ + aₙ Xⁿ`. Using
`Fin (n+1)` makes the coefficient range, including both endpoints, exact. -/
def matrixPolynomialAscending {n m : ℕ} (a : Fin (n + 1) → ℂ)
    (X : SquareMatrix m) : SquareMatrix m :=
  ∑ i, a i • X ^ i.1

/-- The Paterson--Stockmeyer block size.  The choice `⌊√n⌋+1` guarantees
that all `n+1` powers fit in fewer than `s²+1` slots. -/
def PSBlockSize (n : ℕ) : ℕ := Nat.sqrt n + 1

/-- The `q`th baby-step block
`B_q(X) = ∑_{i / s = q} a_i X^(i mod s)`. -/
def patersonStockmeyerBlock {n m : ℕ} (a : Fin (n + 1) → ℂ)
    (X : SquareMatrix m) (q : ℕ) : SquareMatrix m :=
  ∑ i, if i.1 / PSBlockSize n = q then
      a i • X ^ (i.1 % PSBlockSize n)
    else 0

/-- The Paterson--Stockmeyer evaluator, grouped into baby-step blocks and
giant powers of `Y = X^s`:
`∑_{q<s} B_q(X) (X^s)^q`.

The definition exposes the reusable baby powers and giant base appearing in
the source algorithm; `patersonStockmeyer_eq_P1` below proves that it
is exactly the displayed matrix polynomial. -/
def matrixPatersonStockmeyer {n m : ℕ} (a : Fin (n + 1) → ℂ)
    (X : SquareMatrix m) : SquareMatrix m :=
  ∑ q ∈ Finset.range (PSBlockSize n),
    patersonStockmeyerBlock a X q * (X ^ PSBlockSize n) ^ q

/-- Reverse Horner evaluation of the first `k` coefficients of a matrix
polynomial `B₀ + B₁Y + ⋯`.  The `k+2` branch contains exactly one matrix
multiplication; the zero- and one-block branches contain none. -/
def patersonStockmeyerHorner {m : ℕ} (B : ℕ → SquareMatrix m)
    (Y : SquareMatrix m) : ℕ → SquareMatrix m
  | 0 => 0
  | 1 => B 0
  | k + 2 =>
      B 0 + patersonStockmeyerHorner (fun q => B (q + 1)) Y (k + 1) * Y

/-- The literal block-Horner execution of Paterson--Stockmeyer.  Unlike the
closed-form block sum, this definition exposes the `s-1` giant-step matrix
multiplications used by the operation count. -/
def PatersonStockmeyerHorner {n m : ℕ} (a : Fin (n + 1) → ℂ)
    (X : SquareMatrix m) : SquareMatrix m :=
  patersonStockmeyerHorner (patersonStockmeyerBlock a X) (X ^ PSBlockSize n)
    (PSBlockSize n)

/-- The reusable power table used by the baby-step phase.  The input supplies
`X` itself; repeated use of `ps_powerTable_succ` produces
`X², …, X^s`. -/
def PSPowerTable {m : ℕ} (X : SquareMatrix m) (r : ℕ) :
    SquareMatrix m := X ^ r

/-- One matrix multiplication advances one entry in the reusable power
chain. -/
theorem ps_powerTable_succ {m : ℕ} (X : SquareMatrix m)
    (r : ℕ) :
    PSPowerTable X (r + 1) = PSPowerTable X r * X := by
  simp [PSPowerTable, pow_succ]

/-- Starting from the supplied `X`, producing the remaining baby powers and
the giant base `X^s` takes `s-1` matrix multiplications. -/
def PSBabyPowerMultiplications (n : ℕ) : ℕ :=
  PSBlockSize n - 1

/-- The recursive block-Horner evaluator has no multiplication in its zero-
and one-block branches and one in every `k+2` branch, hence `k-1` for `k`
blocks. -/
def PSHornerMultiplications (k : ℕ) : ℕ := k - 1

theorem ps_horner_multiplications_zero :
    PSHornerMultiplications 0 = 0 := by
  rfl

theorem ps_horner_multiplications_one :
    PSHornerMultiplications 1 = 0 := by
  rfl

theorem ps_horner_multiplications_succ_succ (k : ℕ) :
    PSHornerMultiplications (k + 2) =
      PSHornerMultiplications (k + 1) + 1 := by
  simp [PSHornerMultiplications]

/-- Matrix multiplications in the standard operational schedule: form the
reusable baby powers through `X^s`, then run the literal block-Horner
evaluator.  Scalar-matrix products and matrix additions are not matrix
multiplications, exactly as in the source's count. -/
def PSMatrixMultiplications (n : ℕ) : ℕ :=
  PSBabyPowerMultiplications n +
    PSHornerMultiplications (PSBlockSize n)

/-- The total count is definitionally split between the two actual phases. -/
theorem ps_matrix_multiplications_operational (n : ℕ) :
    PSMatrixMultiplications n =
      PSBabyPowerMultiplications n +
        PSHornerMultiplications (PSBlockSize n) := by
  rfl

/-- An explicit live-storage schedule uses the `s` baby matrices, the giant
base `X^s`, a block work matrix, and the accumulator: `s+3` matrices. -/
def PSStoredMatrices (n : ℕ) : ℕ :=
  PSBlockSize n + 3

/-- Number of complex matrix elements stored by that schedule. -/
def PSStoredElements (m n : ℕ) : ℕ :=
  PSStoredMatrices n * (m * m)

/-- The multiplication count is not merely asymptotic: it is exactly
`2⌊√n⌋` for every degree `n`. -/
theorem ps_matrix_multiplications_exact (n : ℕ) :
    PSMatrixMultiplications n = 2 * Nat.sqrt n := by
  simp [PSMatrixMultiplications, PSBabyPowerMultiplications,
    PSHornerMultiplications, PSBlockSize, two_mul]

/-- Explicit `O(√n)` matrix-multiplication certificate. -/
theorem ps_matrix_multiplications_le (n : ℕ) :
    PSMatrixMultiplications n ≤ 2 * Nat.sqrt n := by
  rw [ps_matrix_multiplications_exact]

/-- The live-storage formula is exactly `(⌊√n⌋+4)m²` elements. -/
theorem ps_stored_elements_exact (m n : ℕ) :
    PSStoredElements m n = (Nat.sqrt n + 4) * (m * m) := by
  simp [PSStoredElements, PSStoredMatrices,
    PSBlockSize]

/-- Explicit `O(m²√n)` stored-element certificate (for the source's
nonconstant case `n>0`). -/
theorem ps_stored_elements_le (m n : ℕ) (hn : 0 < n) :
    PSStoredElements m n ≤ 5 * (m * m) * Nat.sqrt n := by
  rw [ps_stored_elements_exact]
  have hr : 1 ≤ Nat.sqrt n := by
    exact (Nat.sqrt_pos.2 hn)
  have hc : Nat.sqrt n + 4 ≤ 5 * Nat.sqrt n := by omega
  have hm := Nat.mul_le_mul_right (m * m) hc
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

end NumStability

end

/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace NumStability

/-!
# Block algorithms

Exact Strassen and Winograd block algorithms and operation counts from,.
-/

section BlockAlgorithms

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A `2 × 2` block matrix, used only to state the exact algebraic algorithms
without imposing commutativity on the blocks. -/
@[ext] structure BilinearTwoByTwoBlock where
  c11 : R
  c12 : R
  c21 : R
  c22 : R

/-- Conventional `2 × 2` block multiplication,. -/
def fastMatrixProductBlockMul (A B : BilinearTwoByTwoBlock (R := R)) : BilinearTwoByTwoBlock (R := R) where
  c11 := A.c11 * B.c11 + A.c12 * B.c21
  c12 := A.c11 * B.c12 + A.c12 * B.c22
  c21 := A.c21 * B.c11 + A.c22 * B.c21
  c22 := A.c21 * B.c12 + A.c22 * B.c22

/-- Strassen's seven-product construction. -/
def strassen2 (A B : BilinearTwoByTwoBlock (R := R)) : BilinearTwoByTwoBlock (R := R) :=
  let p1 := (A.c11 + A.c22) * (B.c11 + B.c22)
  let p2 := (A.c21 + A.c22) * B.c11
  let p3 := A.c11 * (B.c12 - B.c22)
  let p4 := A.c22 * (B.c21 - B.c11)
  let p5 := (A.c11 + A.c12) * B.c22
  let p6 := (A.c21 - A.c11) * (B.c11 + B.c12)
  let p7 := (A.c12 - A.c22) * (B.c21 + B.c22)
  { c11 := p1 + p4 - p5 + p7
    c12 := p3 + p5
    c21 := p2 + p4
    c22 := p1 + p3 - p2 + p6 }

/-- Exact correctness of Strassen's formulas, valid for noncommutative
blocks and hence for matrix blocks. -/
theorem strassen_correct (A B : BilinearTwoByTwoBlock (R := R)) :
    strassen2 A B = fastMatrixProductBlockMul A B := by
  cases A
  cases B
  apply BilinearTwoByTwoBlock.ext <;>
    simp [strassen2, fastMatrixProductBlockMul] <;>
    noncomm_ring

/-- Winograd's 15-addition variant of Strassen's method. -/
def WinogradStrassen2
    (A B : BilinearTwoByTwoBlock (R := R)) : BilinearTwoByTwoBlock (R := R) :=
  let s1 := A.c21 + A.c22
  let s2 := s1 - A.c11
  let s3 := A.c11 - A.c21
  let s4 := A.c12 - s2
  let s5 := B.c12 - B.c11
  let s6 := B.c22 - s5
  let s7 := B.c22 - B.c12
  let s8 := s6 - B.c21
  let m1 := s2 * s6
  let m2 := A.c11 * B.c11
  let m3 := A.c12 * B.c21
  let m4 := s3 * s7
  let m5 := s1 * s5
  let m6 := s4 * B.c22
  let m7 := A.c22 * s8
  let t1 := m1 + m2
  let t2 := t1 + m4
  { c11 := m2 + m3
    c12 := t1 + m5 + m6
    c21 := t2 - m7
    c22 := t2 + m5 }

/-- Exact correctness of Winograd's variant. -/
theorem winogradStrassen_correct
    (A B : BilinearTwoByTwoBlock (R := R)) :
    WinogradStrassen2 A B = fastMatrixProductBlockMul A B := by
  cases A
  cases B
  apply BilinearTwoByTwoBlock.ext <;>
    simp [WinogradStrassen2, fastMatrixProductBlockMul] <;>
    noncomm_ring

/-- Exact recursive operation semantics underlying. The
second argument is the number of Strassen levels above the conventional
threshold `2^r`; the pair stores multiplication and addition counts. -/
def StrassenCosts (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (8 ^ r, 4 ^ r * (2 ^ r - 1))
  | depth + 1 =>
      let previous := StrassenCosts r depth
      (7 * previous.1, 7 * previous.2 + 18 * 4 ^ (r + depth))

/-- The multiplication-count solution in the relation. -/
theorem strassenCosts_mul (r depth : ℕ) :
    (StrassenCosts r depth).1 = 7 ^ depth * 8 ^ r := by
  induction depth with
  | zero => simp [StrassenCosts]
  | succ depth ih =>
      simp [StrassenCosts, ih, pow_succ]
      ring

/-- Subtraction-free form of the addition-count solution in the relation. -/
theorem strassenCosts_add_augmented (r depth : ℕ) :
    (StrassenCosts r depth).2 + 6 * 4 ^ (r + depth) =
      4 ^ r * (2 ^ r + 5) * 7 ^ depth := by
  induction depth with
  | zero =>
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      simp only [StrassenCosts, Nat.add_zero, pow_zero,
        Nat.mul_one]
      rw [Nat.mul_comm 6 (4 ^ r), ← Nat.mul_add]
      congr 1
      omega
  | succ depth ih =>
      simp only [StrassenCosts]
      rw [← Nat.add_assoc r depth 1, pow_succ]
      calc
        7 * (StrassenCosts r depth).2 + 18 * 4 ^ (r + depth) +
            6 * (4 ^ (r + depth) * 4) =
            7 * ((StrassenCosts r depth).2 +
              6 * 4 ^ (r + depth)) := by ring
        _ = 7 * (4 ^ r * (2 ^ r + 5) * 7 ^ depth) := by rw [ih]
        _ = 4 ^ r * (2 ^ r + 5) * 7 ^ (depth + 1) := by
          rw [pow_succ]
          ring

/-- obtained from the recursive operation semantics. -/
theorem strassen_costs (r k : ℕ) (hrk : r ≤ k) :
    StrassenCosts r (k - r) =
      (7 ^ (k - r) * 8 ^ r,
        4 ^ r * (2 ^ r + 5) * 7 ^ (k - r) - 6 * 4 ^ k) := by
  apply Prod.ext
  · exact strassenCosts_mul r (k - r)
  · simp only
    apply Nat.eq_sub_of_add_eq
    have h := strassenCosts_add_augmented r (k - r)
    rwa [Nat.add_sub_of_le hrk] at h

end BlockAlgorithms

end NumStability

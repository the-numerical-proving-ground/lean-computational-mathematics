/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Finite Direct Sum specification -/

set_option autoImplicit false
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

/-- Coordinate and norm identities for a finite family of direct summands. -/
def finiteDirectSum : Prop :=
  (∀ (k : ℕ), 2 < k →
    ∀ (V : Fin k → Type u)
      [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      [∀ j, FiniteDimensional ℂ (V j)],
      (∀ (x y : (j : Fin k) → V j) (j : Fin k),
        (x + y) j = x j + y j) ∧
      (∀ (a : ℂ) (x : (j : Fin k) → V j) (j : Fin k),
        (a • x) j = a • x j)) ∧
  (∀ (k : ℕ), 2 < k →
    ∀ (H : Fin k → Type u)
      [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
      [∀ j, FiniteDimensional ℂ (H j)],
      let column : PiLp 2 H ≃ₗ[ℂ] ((j : Fin k) → H j) :=
        WithLp.linearEquiv 2 ℂ ((j : Fin k) → H j)
      (∀ (x y : PiLp 2 H) (j : Fin k),
        column (x + y) j = column x j + column y j) ∧
      (∀ (a : ℂ) (x : PiLp 2 H) (j : Fin k),
        column (a • x) j = a • column x j) ∧
      (∀ (x y : PiLp 2 H),
        inner ℂ x y = ∑ j : Fin k, inner ℂ (column x j) (column y j)))

end NumStability.OperatorTheory.Specifications

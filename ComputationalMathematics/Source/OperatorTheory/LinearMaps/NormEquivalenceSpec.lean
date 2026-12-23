/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Norm Equivalence specification -/

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Two-sided comparison of arbitrary norms on a finite-dimensional space. -/
def normEquivalence : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (N₁ N₂ : Seminorm ℂ V),
    (∀ x : V, N₁ x = 0 ↔ x = 0) →
    (∀ x : V, N₂ x = 0 ↔ x = 0) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : V, c * N₁ x ≤ N₂ x ∧ N₂ x ≤ C * N₁ x

end NumStability.OperatorTheory.Specifications

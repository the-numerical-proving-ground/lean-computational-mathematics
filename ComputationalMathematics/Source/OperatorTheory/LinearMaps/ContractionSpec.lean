/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Contraction specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- The operator norm is at most one. -/
def IsContractive {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) : Prop :=
  ‖A.toContinuousLinearMap‖ ≤ 1

/-- Equivalence between the contraction predicate and the unit norm bound. -/
def contractionNotation : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    IsContractive A ↔ ‖A.toContinuousLinearMap‖ ≤ 1

end NumStability.OperatorTheory.Specifications

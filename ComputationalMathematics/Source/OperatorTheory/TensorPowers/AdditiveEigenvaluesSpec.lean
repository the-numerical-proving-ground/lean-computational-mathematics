/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveOperatorSpec
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Additive Eigenvalues specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

/-- Sums of eigenvalues obtained by applying the generator in each slot of a pure tensor. -/
def additiveEigenvalues : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H) (z : ℂ),
    Module.End.HasEigenvalue (additiveTensorOperator k hk A) z →
      ∃ a : Fin k → ℂ, (∀ j, Module.End.HasEigenvalue A (a j)) ∧ z = ∑ j, a j

end NumStability.OperatorTheory.Specifications

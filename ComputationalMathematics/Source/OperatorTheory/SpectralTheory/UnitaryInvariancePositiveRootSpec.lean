/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Unitary Invariance Positive Root specification -/

set_option autoImplicit false
open scoped BigOperators
universe u
namespace NumStability.OperatorTheory.Specifications
/-- Unitary invariance of the norms computed with the positive square root of the Gram operator. -/
noncomputable def unitaryInvariancePositiveRootChoice : Prop := by
  classical
  exact ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H],
    let F : (H →ₗ[ℂ] H) → ℝ := fun B =>
      let G := (LinearMap.adjoint B).comp B
      let P := NumStability.positiveSquareRoot G
        (LinearMap.isPositive_adjoint_comp_self B)
      let hs : P.IsPositive := NumStability.positiveSquareRoot_isPositive G
        (LinearMap.isPositive_adjoint_comp_self B)
      let s : Fin (Module.finrank ℂ H) → ℝ := hs.isSymmetric.eigenvalues rfl
      Real.sqrt (∑ i : Fin (Module.finrank ℂ H), s i ^ 2)
    ∀ (A U V : H →ₗ[ℂ] H),
      U ∈ unitary (H →ₗ[ℂ] H) → V ∈ unitary (H →ₗ[ℂ] H) →
      ‖A.toContinuousLinearMap‖ = ‖(U.comp (A.comp V)).toContinuousLinearMap‖ ∧
        F A = F (U.comp (A.comp V))
end NumStability.OperatorTheory.Specifications

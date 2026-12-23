/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot

/-! # Absolute Value Positive Root specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Characterization of the operator absolute value as the unique positive square root of its Gram operator. -/
def absoluteValuePositiveRootChoice : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let G := (LinearMap.adjoint A).comp A
    let absOp := NumStability.positiveSquareRoot G
      (LinearMap.isPositive_adjoint_comp_self A)
    G.IsPositive ∧
      absOp.IsPositive ∧
      absOp.comp absOp = G ∧
      ∀ B : H →ₗ[ℂ] H, B.IsPositive → B.comp B = G → B = absOp

end NumStability.OperatorTheory.Specifications

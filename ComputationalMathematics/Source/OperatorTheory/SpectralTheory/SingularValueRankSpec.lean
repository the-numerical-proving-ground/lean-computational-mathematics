/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.AbsoluteValue

/-! # Singular Value Rank specification -/

set_option autoImplicit false

namespace NumStability.OperatorTheory.Specifications

/-- Rank as the number of nonzero singular values with multiplicity. -/
def singularValueRank.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) (i : Fin (Module.finrank ℂ H)),
    let rank := Module.finrank ℂ A.range
    (0 < NumStability.linearMapSingularValue A i ↔ i.val < rank) ∧
    (NumStability.linearMapSingularValue A i = 0 ↔ rank ≤ i.val)

end NumStability.OperatorTheory.Specifications

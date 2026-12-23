/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-! # Gram Schmidt specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Orthonormalization by successive removal of orthogonal projections. -/
def gramSchmidt : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H],
    let n := Module.finrank ℂ H
    ∀ (X : Fin n → H), LinearIndependent ℂ X →
      ∃ (Q : Fin n → H),
        Orthonormal ℂ Q ∧
          ∀ (k : ℕ), 1 ≤ k → k ≤ n →
            Submodule.span ℂ {x : H | ∃ i : Fin n, i.val < k ∧ X i = x} =
              Submodule.span ℂ {x : H | ∃ i : Fin n, i.val < k ∧ Q i = x}

end NumStability.OperatorTheory.Specifications

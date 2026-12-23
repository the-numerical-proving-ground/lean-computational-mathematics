/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions

/-! # Wedge Alternating specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- Alternation of the wedge product under permutations and repeated factors. -/
def wedgeAlternating : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k) (x : Fin k → H),
    (∀ i j : Fin k, i ≠ j →
      normalizedWedge k hk (fun r => x (Equiv.swap i j r)) =
        -normalizedWedge k hk x) ∧
    ((∃ i j : Fin k, i ≠ j ∧ x i = x j) →
      normalizedWedge k hk x = 0)

end

end NumStability.OperatorTheory.Specifications

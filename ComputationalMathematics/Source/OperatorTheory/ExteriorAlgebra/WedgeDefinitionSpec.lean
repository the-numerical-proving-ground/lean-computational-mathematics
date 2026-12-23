/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions

/-! # Wedge Definition specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- Construction of a normalized alternating product by a signed sum over permutations. -/
def wedgeDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k) (x : Fin k → H),
    normalizedWedge k hk x =
      (((Real.sqrt (Nat.factorial k : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin k),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) •
            PiTensorProduct.tprod ℂ (fun i : Fin k => x (σ i)))

end

end NumStability.OperatorTheory.Specifications

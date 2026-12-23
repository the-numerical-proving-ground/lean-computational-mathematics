/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveDefinite
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.PositiveTerminologySpec

/-! # Positive Terminology -/

set_option autoImplicit false
open scoped ComplexOrder

namespace NumStability.OperatorTheory

theorem positiveTerminology : Specifications.positiveTerminologyUsingPosDef := by
  refine ⟨?_, ?_⟩
  · intro H _ _ _ A hA
    have hSym : A.IsSymmetric := (LinearMap.eq_adjoint_iff A A).mp hA
    refine ⟨fun x => (hSym.coe_re_inner_self_apply x).symm, ?_,
      LinearMap.nonneg_iff_isPositive, ?_⟩
    · constructor
      · intro h x
        exact h.re_inner_nonneg_right x
      · intro h
        refine ⟨hSym, ?_⟩
        intro x
        rw [hSym x x]
        exact h x
    · intro n E
      exact NumStability.posDef_toMatrix_iff_re_inner_pos E A hA
  · intro H _ _ _ A B _hA _hB
    exact LinearMap.le_def

end NumStability.OperatorTheory

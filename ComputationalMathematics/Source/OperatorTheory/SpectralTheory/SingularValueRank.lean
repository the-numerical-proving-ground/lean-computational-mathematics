/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SingularValueRank
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SingularValueRankSpec

/-! # Singular Value Rank -/

set_option autoImplicit false

namespace NumStability.OperatorTheory

theorem singularValueRank.{u} : Specifications.singularValueRank.{u} := by
  intro H _ _ _ A i
  have hpos := NumStability.linearMapSingularValue_pos_iff_lt_finrank_range A i
  refine ⟨hpos, ?_⟩
  constructor
  · intro hzero
    exact le_of_not_gt fun hi => (hpos.mpr hi).ne' hzero
  · intro hi
    exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hi) (hpos.mp h))
      (NumStability.linearMapSingularValue_nonneg A i)

end NumStability.OperatorTheory

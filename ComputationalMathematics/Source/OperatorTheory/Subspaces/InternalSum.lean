/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.SumIsometry
import ComputationalMathematics.Source.OperatorTheory.Subspaces.UniqueDecomposition

/-! # Internal Sum -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem internalSum : Specifications.internalSum.{u} := by
  intro H _ _ _ M N
  refine ⟨?_, ?_, (uniqueDecomposition H M N).1⟩
  · exact isCompl_iff.trans (and_congr disjoint_iff codisjoint_iff)
  · intro hN
    obtain ⟨happly, hiso, hsurj⟩ := sumIsometry H M N hN
    exact ⟨⟨hiso.injective, hsurj⟩, hiso, happly⟩

end NumStability.OperatorTheory

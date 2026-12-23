/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.DirectSumSpec

/-! # Unique Decomposition -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem uniqueDecomposition : Specifications.uniqueDecomposition.{u} := by
  intro H _ _ _ M N
  have decompose (h : IsCompl M N) (x : H) :
      ∃! p : M × N, p.1.val + p.2.val = x :=
    Submodule.existsUnique_add_of_isCompl_prod h x
  constructor
  · exact decompose
  · intro hN x
    have hcompl : IsCompl M N := by
      rw [hN]
      exact M.isCompl_orthogonal
    refine ⟨decompose hcompl x, ?_⟩
    intro p _
    have hp : p.2.val ∈ Mᗮ := by simpa only [hN] using p.2.property
    exact (M.mem_orthogonal p.2.val).mp hp p.1.val p.1.property

end NumStability.OperatorTheory

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.DirectSumSpec
import ComputationalMathematics.Analysis.InnerProductSpace.Submodule.OrthogonalBlocks

/-! # Blocks -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem blocks : Specifications.blocks.{u} := by
  intro H _ _ _ M N A hN
  subst N
  constructor
  · intro p
    change WithLp.toLp 2
      (LinearMap.adjoint M.subtype (A ((WithLp.ofLp p).1.val + (WithLp.ofLp p).2.val)),
       LinearMap.adjoint Mᗮ.subtype (A ((WithLp.ofLp p).1.val + (WithLp.ofLp p).2.val))) = _
    simp only [map_add, LinearMap.comp_apply, Submodule.subtype_apply]
  · exact NumStability.orthogonal_blocks_reconstruct M A

end NumStability.OperatorTheory

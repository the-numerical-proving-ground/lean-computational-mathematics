/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.OrthogonalSummation
import ComputationalMathematics.Source.OperatorTheory.Subspaces.DirectSumSpec

/-! # Sum Isometry -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

open OrthogonalSummation

theorem sumIsometry : Specifications.sumIsometry.{u} := by
  intro H _ _ _ M N hN
  subst N
  change (∀ p : HilbertPair M Mᗮ, sumFunction M Mᗮ p = hilbertPairValue p) ∧
    Isometry (sumFunction M Mᗮ) ∧ Function.Surjective (sumFunction M Mᗮ)
  exact ⟨sumFunction_apply M Mᗮ, sumFunction_isometry M, (sumFunction_bijective M).surjective⟩

end NumStability.OperatorTheory

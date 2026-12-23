/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.GeometricVolumeSpec
import ComputationalMathematics.Analysis.InnerProductSpace.OrthogonalShearReduction

/-! # Geometric Volume -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem gramDeterminantVolume : Specifications.gramDeterminantVolume := by
  intro n k x
  exact det_real_gram_eq_intrinsicTupleVolume_sq x

theorem volumeShear : Specifications.volumeShear := by
  refine ⟨?_,?_,?_⟩
  · intro n k x i c
    exact ⟨det_real_gram_sideShear x i c,intrinsicTupleVolume_sideShear x i c⟩
  · intro n k x
    exact exists_applyShears_pairwise_orthogonal x
  · intro n k x hx
    exact det_real_gram_eq_intrinsicTupleVolume_sq x

end NumStability.OperatorTheory

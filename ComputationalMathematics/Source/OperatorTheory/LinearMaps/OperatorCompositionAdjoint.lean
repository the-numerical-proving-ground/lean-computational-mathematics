/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OrthonormalCoordinateAdjoint
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorCompositionAdjointSpec

/-! # Operator Composition Adjoint -/

set_option autoImplicit false

universe u v w

namespace NumStability.OperatorTheory

theorem operatorCompositionThroughMiddleBasis :
    Specifications.operatorCompositionThroughMiddleBasis.{u, v, w} := by
  intro H K L _ _ _ _ _ _ _ _ _ n m p E F G A B
  dsimp only
  have hF := orthonormalBasis_synthesis_comp_adjoint F
  have hAB := toEuclideanLin_toMatrix_eq_adjoint_synthesis E G (B.comp A)
  have hmat := LinearMap.toMatrix_comp E.toBasis F.toBasis G.toBasis B A
  refine ⟨hF, hAB, ?_, ?_, ?_, hmat⟩
  · rw [hF, LinearMap.id_comp]
  · apply LinearMap.ext
    intro x
    rfl
  · rw [← toEuclideanLin_toMatrix_eq_adjoint_synthesis F G B,
      ← toEuclideanLin_toMatrix_eq_adjoint_synthesis E F A]
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.toLin_mul
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℂ).toBasis _ _).symm

end NumStability.OperatorTheory

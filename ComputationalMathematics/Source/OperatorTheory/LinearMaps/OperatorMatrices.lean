/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorMatricesSpec

/-! # Operator Matrices -/

set_option autoImplicit false
universe u v w

namespace NumStability.OperatorTheory

theorem operatorMatrices : Specifications.operatorMatrices.{u, v} := by
  constructor
  · intro V W _ _ _ _ _ _ n m E F A
    refine ⟨LinearMap.toMatrix E F A, ?_, ?_⟩
    · intro x
      exact (LinearMap.toMatrix_mulVec_repr E F A x).symm
    · intro M hM
      ext i j
      have h := congrFun (hM (E j)) i
      simpa [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
        using h.symm
  · intro H K _ _ _ _ _ _ n m E F A i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact F.repr_apply_apply (A (E j)) i

end NumStability.OperatorTheory

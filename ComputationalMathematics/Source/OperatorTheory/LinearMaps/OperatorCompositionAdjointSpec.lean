/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Operator Composition Adjoint specification -/

set_option autoImplicit false

universe u v w

namespace NumStability.OperatorTheory.Specifications

/-- Multiplication of coordinate matrices using a common intermediate basis. -/
def operatorCompositionThroughMiddleBasis : Prop :=
  ∀ (H : Type u) (K : Type v) (L : Type w)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]
    (n m p : ℕ) (E : OrthonormalBasis (Fin n) ℂ H)
    (F : OrthonormalBasis (Fin m) ℂ K) (G : OrthonormalBasis (Fin p) ℂ L)
    (A : H →ₗ[ℂ] K) (B : K →ₗ[ℂ] L),
    let e := E.repr.symm.toLinearMap
    let f := F.repr.symm.toLinearMap
    let g := G.repr.symm.toLinearMap
    f.comp (LinearMap.adjoint f) = LinearMap.id ∧
    Matrix.toEuclideanLin (LinearMap.toMatrix E.toBasis G.toBasis (B.comp A)) =
      (LinearMap.adjoint g).comp ((B.comp A).comp e) ∧
    (LinearMap.adjoint g).comp ((B.comp A).comp e) =
      (LinearMap.adjoint g).comp ((B.comp ((f.comp (LinearMap.adjoint f)).comp A)).comp e) ∧
    (LinearMap.adjoint g).comp ((B.comp ((f.comp (LinearMap.adjoint f)).comp A)).comp e) =
      ((LinearMap.adjoint g).comp (B.comp f)).comp ((LinearMap.adjoint f).comp (A.comp e)) ∧
    ((LinearMap.adjoint g).comp (B.comp f)).comp ((LinearMap.adjoint f).comp (A.comp e)) =
      Matrix.toEuclideanLin
        (LinearMap.toMatrix F.toBasis G.toBasis B * LinearMap.toMatrix E.toBasis F.toBasis A) ∧
    LinearMap.toMatrix E.toBasis G.toBasis (B.comp A) =
      LinearMap.toMatrix F.toBasis G.toBasis B * LinearMap.toMatrix E.toBasis F.toBasis A

end NumStability.OperatorTheory.Specifications

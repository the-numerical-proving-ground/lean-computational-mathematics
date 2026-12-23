/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthonormal coordinate maps and synthesis adjoints

The Euclidean realization of a rectangular coordinate matrix is obtained by
synthesizing in the domain basis, applying the original map, and taking the
adjoint of synthesis in the codomain basis. A synthesis map composed with
its adjoint is the identity on the original Hilbert space.
-/

set_option autoImplicit false

namespace NumStability

variable {𝕜 H K ι κ : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [FiniteDimensional 𝕜 K]
variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Interpreting the coordinate matrix as a Euclidean operator gives the
composition of synthesis, the original operator, and the adjoint of synthesis. -/
theorem toEuclideanLin_toMatrix_eq_adjoint_synthesis
    (E : OrthonormalBasis ι 𝕜 H) (F : OrthonormalBasis κ 𝕜 K) (A : H →ₗ[𝕜] K) :
    Matrix.toEuclideanLin (LinearMap.toMatrix E.toBasis F.toBasis A) =
      (LinearMap.adjoint F.repr.symm.toLinearMap).comp (A.comp E.repr.symm.toLinearMap) := by
  rw [F.repr.symm.adjoint_toLinearMap_eq_symm]
  apply LinearMap.ext
  intro x
  change Matrix.toEuclideanLin (LinearMap.toMatrix E.toBasis F.toBasis A) x =
    F.repr (A (E.repr.symm x))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    toEuclideanLin_toMatrix_apply_repr E F A (E.repr.symm x)

/-- The synthesis adjoint is a right inverse of synthesis in an orthonormal basis. -/
theorem orthonormalBasis_synthesis_comp_adjoint (F : OrthonormalBasis κ 𝕜 K) :
    F.repr.symm.toLinearMap.comp (LinearMap.adjoint F.repr.symm.toLinearMap) = LinearMap.id := by
  rw [F.repr.symm.adjoint_toLinearMap_eq_symm]
  apply LinearMap.ext
  intro x
  exact F.repr.symm_apply_apply x

end NumStability

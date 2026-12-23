/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Rectangular blocks with a prescribed row map

The input inclusion and the ambient operator are independent of how the
projection onto the row space is represented. The inner product identity
determines the block even when only the row space admits a projection.
-/

noncomputable section
set_option autoImplicit false
namespace NumStability

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Apply the ambient endomorphism to a column vector, then apply the row map. -/
def submoduleBlockWith (X Y : Submodule 𝕜 H) (P : H →ₗ[𝕜] X)
    (A : H →ₗ[𝕜] H) : Y →ₗ[𝕜] X :=
  P.comp (A.comp Y.subtype)

/-- A row map adjoint to the inclusion preserves all pairings against row vectors. -/
theorem inner_submoduleBlockWith (X Y : Submodule 𝕜 H) (P : H →ₗ[𝕜] X)
    (hP : ∀ (x : X) (z : H), inner 𝕜 x (P z) = inner 𝕜 (x : H) z)
    (A : H →ₗ[𝕜] H) (x : X) (y : Y) :
    inner 𝕜 x (submoduleBlockWith X Y P A y) = inner 𝕜 (x : H) (A y) :=
  hP x (A y)

/-- The resulting block agrees with projection onto the row space. -/
theorem submoduleBlockWith_eq_projection (X Y : Submodule 𝕜 H) [X.HasOrthogonalProjection]
    (P : H →ₗ[𝕜] X) (hP : ∀ (x : X) (z : H), inner 𝕜 x (P z) = inner 𝕜 (x : H) z)
    (A : H →ₗ[𝕜] H) :
    submoduleBlockWith X Y P A = submoduleBlockWith X Y X.orthogonalProjectionOnto.toLinearMap A := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left 𝕜
  intro x
  exact (inner_submoduleBlockWith X Y P hP A x y).trans
    (X.inner_orthogonalProjectionOnto_eq_of_mem_left x (A y)).symm

end NumStability

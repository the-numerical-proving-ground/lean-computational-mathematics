/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.DirectSumSpec
import ComputationalMathematics.Analysis.InnerProductSpace.Submodule.OrthogonalBlocks

/-! # Block Operations -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem blockOperations : Specifications.blockOperations.{u} := by
  intro H _ _ _ M N A A' a hN
  subst N
  dsimp only
  have hadd (X Y : Submodule ℂ H) :
      (LinearMap.adjoint X.subtype).comp ((A + A').comp Y.subtype) =
        (LinearMap.adjoint X.subtype).comp (A.comp Y.subtype) +
          (LinearMap.adjoint X.subtype).comp (A'.comp Y.subtype) := by
    ext y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  have hsmul (X Y : Submodule ℂ H) :
      (LinearMap.adjoint X.subtype).comp ((a • A).comp Y.subtype) =
        a • (LinearMap.adjoint X.subtype).comp (A.comp Y.subtype) := by
    ext y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  have hzero (X Y : Submodule ℂ H) :
      (LinearMap.adjoint X.subtype).comp ((0 : H →ₗ[ℂ] H).comp Y.subtype) = 0 := by
    simp
  have hid (X : Submodule ℂ H) :
      (LinearMap.adjoint X.subtype).comp ((LinearMap.id : H →ₗ[ℂ] H).comp X.subtype) =
        LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    exact LinearMap.adjoint_inner_left X.subtype y (X.subtype x)
  have hMN :
      (LinearMap.adjoint M.subtype).comp ((LinearMap.id : H →ₗ[ℂ] H).comp Mᗮ.subtype) = 0 := by
    apply LinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro u
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply,
      LinearMap.adjoint_inner_left, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal u.property v.property
  have hNM :
      (LinearMap.adjoint Mᗮ.subtype).comp ((LinearMap.id : H →ₗ[ℂ] H).comp M.subtype) = 0 := by
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply,
      LinearMap.adjoint_inner_left, inner_zero_left]
    exact Submodule.inner_right_of_mem_orthogonal u.property v.property
  exact ⟨hadd M M, hadd M Mᗮ, hadd Mᗮ M, hadd Mᗮ Mᗮ,
    hsmul M M, hsmul M Mᗮ, hsmul Mᗮ M, hsmul Mᗮ Mᗮ,
    hzero M M, hzero M Mᗮ, hzero Mᗮ M, hzero Mᗮ Mᗮ,
    hid M, hMN, hNM, hid Mᗮ,
    NumStability.orthogonal_compression_comp M M M A A',
    NumStability.orthogonal_compression_comp M M Mᗮ A A',
    NumStability.orthogonal_compression_comp M Mᗮ M A A',
    NumStability.orthogonal_compression_comp M Mᗮ Mᗮ A A',
    NumStability.orthogonal_compression_adjoint M M A,
    NumStability.orthogonal_compression_adjoint M Mᗮ A,
    NumStability.orthogonal_compression_adjoint Mᗮ M A,
    NumStability.orthogonal_compression_adjoint Mᗮ Mᗮ A⟩

end NumStability.OperatorTheory

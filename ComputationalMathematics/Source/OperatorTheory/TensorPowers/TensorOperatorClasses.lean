/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorNormal
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorOperatorClassesSpec
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Tensor Operator Classes -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
universe u

namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem tensorHermitian : Specifications.tensorHermitian.{u} := by
  refine ⟨fun H _ _ _ A B hA hB => tensorProduct_map_adjoint_eq_self A B hA hB, ?_⟩
  let H := EuclideanSpace ℂ (Fin 1)
  let I : H →ₗ[ℂ] H := LinearMap.id
  refine ⟨1, Complex.I • I, Complex.I • I, ?_, ?_⟩
  · rw [tensorProduct_map_smul_id, Complex.I_mul_I]
    apply LinearMap.ext
    intro x
    simp only [map_smulₛₗ, LinearMap.adjoint_id]
    change ((starRingEnd ℂ) (-1)) • x = (-1 : ℂ) • x
    simp
  · intro h
    have hh := LinearMap.congr_fun h.1 (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℂ)))
    have h0 := congrArg (fun x : H => x 0) hh
    simp only [map_smulₛₗ, I, LinearMap.adjoint_id] at h0
    change ((starRingEnd ℂ) Complex.I) * 1 = Complex.I * 1 at h0
    have h1 : -(Complex.I) = Complex.I := by simpa using h0
    have h2 := congrArg Complex.im h1
    norm_num at h2

set_option backward.isDefEq.respectTransparency false in

theorem tensorUnitary : Specifications.tensorUnitary.{u} := by
  refine ⟨fun H _ _ _ A B hA hB => tensorProduct_map_unitary A B hA hB, ?_⟩
  let H := EuclideanSpace ℂ (Fin 1)
  let I : H →ₗ[ℂ] H := LinearMap.id
  refine ⟨1, (2 : ℂ) • I, (2⁻¹ : ℂ) • I, ?_, ?_⟩
  · rw [tensorProduct_map_smul_id]
    norm_num [LinearMap.adjoint_id]
  · intro h
    have hh := LinearMap.congr_fun h.1.1 (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℂ)))
    have h0 := congrArg (fun x : H => x 0) hh
    simp only [map_smulₛₗ, I, LinearMap.adjoint_id] at h0
    change (2 : ℂ) * (((starRingEnd ℂ) 2) * 1) = 1 at h0
    norm_num [map_ofNat] at h0

set_option backward.isDefEq.respectTransparency false in

theorem tensorNormal : Specifications.tensorNormal.{u} := by
  intro H _ _ _ A B
  exact ⟨tensorProduct_map_normal A B, tensorProduct_map_normal_iff A B⟩

end NumStability.OperatorTheory

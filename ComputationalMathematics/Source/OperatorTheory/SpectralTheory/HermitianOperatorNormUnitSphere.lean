/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorNormSupremum
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.HermitianOperatorNormUnitSphereSpec
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorNormUnitSphere

/-! # Hermitian Operator Norm Unit Sphere -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

theorem hermitianOperatorNormUnitSphere : Specifications.hermitianOperatorNormUnitSphere.{u} := by
  intro H _ _ _ A hA
  refine ⟨?_, (operatorNormUnitSphere H A).2⟩
  intro hdim
  let values : Set ℝ := {r | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖}
  let : Nontrivial H := Module.finrank_pos_iff.mp hdim
  obtain ⟨⟨x, hx⟩⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) zero_le_one
  have hnonempty : values.Nonempty := ⟨‖inner ℂ x (A x)‖, x, mem_sphere_zero_iff_norm.mp hx, rfl⟩
  have hbounded : BddAbove values := by
    refine ⟨‖A.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    calc
      ‖inner ℂ y (A y)‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm y (A y)
      _ = ‖A y‖ := by rw [hy, one_mul]
      _ ≤ ‖A.toContinuousLinearMap‖ := by
        simpa only [hy, mul_one] using! A.toContinuousLinearMap.le_opNorm y
  have hsymm : A.IsSymmetric :=
    (A.isSymmetric_iff_isSelfAdjoint).mpr (LinearMap.isSelfAdjoint_iff'.mpr hA.symm)
  have hsup :=
    NumStability.opNorm_eq_sSup_inner_self_sphere_of_isSymmetric A.toContinuousLinearMap hsymm
  change ‖A.toContinuousLinearMap‖ = sSup values at hsup
  change IsLUB values ‖A.toContinuousLinearMap‖
  rw [hsup]
  exact isLUB_csSup hnonempty hbounded

end NumStability.OperatorTheory

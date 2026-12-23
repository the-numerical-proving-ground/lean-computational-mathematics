/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorNormSupremum
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorSphereNorm
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.OperatorNormUnitSphereSpec

/-! # Operator Norm Unit Sphere -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private theorem exists_unit_vector_of_finrank_pos (hdim : 0 < Module.finrank ℂ H) :
    ∃ x : H, ‖x‖ = 1 := by
  let : Nontrivial H := Module.finrank_pos_iff.mp hdim
  obtain ⟨⟨x, hx⟩⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) zero_le_one
  exact ⟨x, mem_sphere_zero_iff_norm.mp hx⟩

private theorem opNorm_zero_and_unitSphere_empty (A : H →ₗ[ℂ] H)
    (hdim : Module.finrank ℂ H = 0) :
    ‖A.toContinuousLinearMap‖ = 0 ∧ {x : H | ‖x‖ = 1} = ∅ := by
  let : Subsingleton H := Module.finrank_zero_iff.mp hdim
  constructor
  · rw [Subsingleton.elim A.toContinuousLinearMap 0, norm_zero]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change ‖x‖ = 1 at hx
    rw [Subsingleton.elim x 0, norm_zero] at hx
    exact zero_ne_one hx

theorem operatorNormUnitSphere : Specifications.operatorNormUnitSphere.{u} := by
  intro H _ _ _ A
  refine ⟨?_, opNorm_zero_and_unitSphere_empty A⟩
  intro hdim
  change IsLUB (OperatorSphereNorm.unitImageNorms A) ‖A.toContinuousLinearMap‖
  simpa only [OperatorSphereNorm.unitSphereNorm_eq_inducedNorm] using
    (OperatorSphereNorm.unitSphereNorm_isLUB A hdim)

theorem operatorNormBilinearUnitSphere : Specifications.operatorNormBilinearUnitSphere.{u} := by
  intro H _ _ _ A
  constructor
  · intro hdim
    let values : Set ℝ := {r | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner ℂ y (A x)‖}
    obtain ⟨x, hx⟩ := exists_unit_vector_of_finrank_pos hdim
    have hnonempty : values.Nonempty := ⟨‖inner ℂ x (A x)‖, x, x, hx, hx, rfl⟩
    have hbounded : BddAbove values := by
      refine ⟨‖A.toContinuousLinearMap‖, ?_⟩
      rintro _ ⟨v, w, hv, hw, rfl⟩
      calc
        ‖inner ℂ w (A v)‖ ≤ ‖w‖ * ‖A v‖ := norm_inner_le_norm w (A v)
        _ = ‖A v‖ := by rw [hw, one_mul]
        _ ≤ ‖A.toContinuousLinearMap‖ := by
          simpa only [hv, mul_one] using! A.toContinuousLinearMap.le_opNorm v
    have hsup := opNorm_eq_sSup_inner_sphere A.toContinuousLinearMap
    change ‖A.toContinuousLinearMap‖ = sSup values at hsup
    change IsLUB values ‖A.toContinuousLinearMap‖
    rw [hsup]
    exact isLUB_csSup hnonempty hbounded
  · intro hdim
    obtain ⟨hnorm, hempty⟩ := opNorm_zero_and_unitSphere_empty A hdim
    refine ⟨hnorm, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    have hx : p.1 ∈ {x : H | ‖x‖ = 1} := hp.1
    simp [hempty] at hx

end NumStability.OperatorTheory

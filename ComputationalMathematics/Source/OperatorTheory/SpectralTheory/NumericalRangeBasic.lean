/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.NumericalRangeCompression
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRangeBasicSpec

/-! # Numerical Range Basic -/

set_option autoImplicit false
universe u

open scoped Pointwise

namespace NumStability.OperatorTheory

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in

private lemma inner_self_of_norm_one {x : H} (hx : ‖x‖ = 1) : inner ℂ x x = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hx]; simp

theorem numericalRangeUnitaryInvariant : Specifications.numericalRangeUnitaryInvariant.{u} := by
  intro H _ _ _ A U hUU hUU'
  have hinner (x y : H) : inner ℂ (U x) (U y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply (LinearMap.adjoint U) U, hUU',
      LinearMap.id_apply]
  let e : H ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofLinearIsometry (U.isometryOfInner hinner) U.adjoint hUU hUU'
  exact (NumStability.unit_quadratic_range_isometry_equiv e A).symm

theorem numericalRangeAffine : Specifications.numericalRangeAffine.{u} := by
  intro H _ _ _ A a b
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_smul_set, LinearMap.id_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a * inner ℂ x (A x), ⟨inner ℂ x (A x), ⟨x, hx, rfl⟩, rfl⟩,
      b * 1, ⟨1, ⟨x, hx, (inner_self_of_norm_one hx).symm⟩, rfl⟩, ?_⟩
    simp [inner_add_right, inner_smul_right, hx]
  · rintro ⟨_, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp [inner_add_right, inner_smul_right, hx, hy, smul_eq_mul]

theorem eigenvalueMemNumericalRange : Specifications.eigenvalueMemNumericalRange.{u} := by
  intro H _ _ _ A lam ⟨v, hv, hAv⟩
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  set x : H := ((‖v‖ : ℂ)⁻¹) • v
  have hx : ‖x‖ = 1 := by
    simp only [x, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)
  refine ⟨x, hx, ?_⟩
  have hAx : A x = lam • x := by
    simp only [x, map_smul, hAv, smul_comm lam]
  rw [hAx, inner_smul_right, inner_self_of_norm_one hx, mul_one]

theorem numericalRangeClosed : Specifications.numericalRangeClosed.{u} := by
  intro H _ _ _ A
  have hset : {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} =
      (fun x : H => inner ℂ x (A x)) '' Metric.sphere (0 : H) 1 := by
    ext z
    simp [eq_comm]
  rw [hset]
  have hA : Continuous A := LinearMap.continuous_of_finiteDimensional A
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  exact ((isCompact_sphere 0 1).image (continuous_id.inner hA)).isClosed

end NumStability.OperatorTheory

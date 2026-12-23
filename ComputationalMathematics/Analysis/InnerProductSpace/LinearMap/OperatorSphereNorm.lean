/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorSphereNormData
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# The induced norm and adjoint on the original Hilbert space

For a finite-dimensional complex endomorphism, the original pairing
determines its adjoint and the supremum on the original unit sphere
gives the induced norm. The zero-space sphere is empty.
-/

set_option autoImplicit false

namespace NumStability.OperatorSphereNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- The pairing uniquely determines the linear-map adjoint. -/
theorem isPairedAdjoint_iff_eq_adjoint (A B : H →ₗ[ℂ] H) :
    isPairedAdjoint A B ↔ B = LinearMap.adjoint A :=
  (LinearMap.eq_adjoint_iff B A).symm

/-- Pointwise commutation is the usual commutation of the original maps. -/
theorem commutesWithPairedAdjoint_iff (A : H →ₗ[ℂ] H) :
    commutesWithPairedAdjoint A ↔
      A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A := by
  constructor
  · rintro ⟨B, hp, hn⟩
    have hb := (isPairedAdjoint_iff_eq_adjoint A B).mp hp
    subst B
    exact LinearMap.ext hn
  · intro h
    exact ⟨LinearMap.adjoint A, (isPairedAdjoint_iff_eq_adjoint A _).mpr rfl,
      fun x => DFunLike.congr_fun h x⟩

/-- The original unit image agrees with the image of the norm-one metric sphere. -/
theorem unitImageNorms_eq_sphere_image (A : H →ₗ[ℂ] H) :
    unitImageNorms A =
      (fun x : H => ‖A.toContinuousLinearMap x‖) '' Metric.sphere (0 : H) 1 := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.mp hx, rfl⟩

/-- The sphere supremum gives the induced operator norm in every dimension. -/
theorem unitSphereNorm_eq_inducedNorm (A : H →ₗ[ℂ] H) :
    unitSphereNorm A = ‖A.toContinuousLinearMap‖ := by
  rw [unitSphereNorm, unitImageNorms_eq_sphere_image, A.toContinuousLinearMap.sSup_sphere_eq_norm]

/-- Positive dimension gives the least upper bound on the nonempty, bounded sphere image. -/
theorem unitSphereNorm_isLUB (A : H →ₗ[ℂ] H) (hdim : 0 < Module.finrank ℂ H) :
    IsLUB (unitImageNorms A) (unitSphereNorm A) := by
  have hbounded : BddAbove (unitImageNorms A) := by
    refine ⟨‖A.toContinuousLinearMap‖, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    simpa only [hx, mul_one] using! A.toContinuousLinearMap.le_opNorm x
  let : Nontrivial H := Module.finrank_pos_iff.mp hdim
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) zero_le_one
  exact isLUB_csSup ⟨‖A x‖, x, mem_sphere_zero_iff_norm.mp hx, rfl⟩ hbounded

/-- The zero space has empty unit sphere and norm supremum zero. -/
theorem unitSphereNorm_eq_zero (A : H →ₗ[ℂ] H) (hdim : Module.finrank ℂ H = 0) :
    unitSphereNorm A = 0 := by
  let : Subsingleton H := Module.finrank_zero_iff.mp hdim
  have hempty : unitImageNorms A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨x, hx, _⟩
    rw [Subsingleton.elim x 0, norm_zero] at hx
    exact zero_ne_one hx
  rw [unitSphereNorm, hempty, Real.sSup_empty]

end NumStability.OperatorSphereNorm

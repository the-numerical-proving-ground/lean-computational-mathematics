/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRadiusSpec
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Order.Compact

/-! # Numerical Radius Definition -/

set_option autoImplicit false

noncomputable section

namespace NumStability.OperatorTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem numericalRadius_eq_sSup_norm_image (A : H →ₗ[ℂ] H) :
    numericalRadius A =
      sSup ((fun z : ℂ => ‖z‖) '' {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}) := by
  unfold numericalRadius OperatorNumericalRadius.unitQuadraticSup
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨inner ℂ x (A x), ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem numericalRadius_isGreatest_norm_image [FiniteDimensional ℂ H] [Nontrivial H]
    (A : H →ₗ[ℂ] H) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)})
      (numericalRadius A) := by
  have hset : {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} =
      (fun x : H => inner ℂ x (A x)) '' Metric.sphere (0 : H) 1 := by
    ext z
    simp [eq_comm]
  rw [numericalRadius_eq_sSup_norm_image, hset]
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  have hA : Continuous A := LinearMap.continuous_of_finiteDimensional A
  have hcompact :
      IsCompact ((fun z : ℂ => ‖z‖) '' ((fun x : H => inner ℂ x (A x)) '' Metric.sphere 0 1)) :=
    ((isCompact_sphere (0 : H) (1 : ℝ)).image (continuous_id.inner hA)).image continuous_norm
  obtain ⟨x⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) (by norm_num : 0 ≤ (1 : ℝ))
  have hs : (Metric.sphere (0 : H) 1).Nonempty := ⟨x, x.property⟩
  obtain ⟨_, hmax⟩ := hcompact.exists_isGreatest ((hs.image _).image _)
  rw [hmax.csSup_eq]
  exact hmax

end NumStability.OperatorTheory

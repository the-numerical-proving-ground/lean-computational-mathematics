/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.OneWayWave
import ComputationalMathematics.Source.ConservationLaws.Acoustics.LinearAcoustics

/-!
# Acoustic characteristic modes



-/

namespace NumStability

private theorem acousticMaterialIdentity
    {bulkModulus density : ℝ}
    (hbulkModulus : 0 < bulkModulus) (hdensity : 0 < density) :
    bulkModulus =
      density * (Real.sqrt (bulkModulus / density)) ^ 2 := by
  have hratio : 0 ≤ bulkModulus / density :=
    div_nonneg hbulkModulus.le hdensity.le
  rw [Real.sq_sqrt hratio]
  field_simp [ne_of_gt hdensity]

/-- The characteristic variable `w₁ = p + ρ c u`, with
`c = sqrt (K / ρ)`, satisfies the right-going one-way wave equation. -/
theorem acousticsRightMode
    {bulkModulus density : ℝ}
    (system : LinearAcousticsSolution bulkModulus density)
    (hbulkModulus : 0 < bulkModulus) (hdensity : 0 < density) :
    0 < Real.sqrt (bulkModulus / density) ∧
      ∀ x t,
        oneWayWaveAt
          (linearAcousticsRightInvariant system.pressure system.velocity
            density (Real.sqrt (bulkModulus / density)))
          (Real.sqrt (bulkModulus / density)) x t := by
  have hratio : 0 < bulkModulus / density :=
    div_pos hbulkModulus hdensity
  constructor
  · exact Real.sqrt_pos.2 hratio
  · intro x t
    exact linearAcousticsRightInvariant_isLinearAdvectionSolutionAt
      system.pressure system.velocity bulkModulus density
      (Real.sqrt (bulkModulus / density)) x t system.density_ne_zero
      (acousticMaterialIdentity hbulkModulus hdensity)
      (system.satisfies x t)

/-- The characteristic variable `w₂ = p - ρ c u`, with
`c = sqrt (K / ρ)`, satisfies the left-going equation with speed `-c`.
Translated profiles for that speed have the printed form `q̃(x + c t)`;
the statement `q₂` at this point is read as the previously named `w₂`. -/
theorem acousticsLeftMode
    {bulkModulus density : ℝ}
    (system : LinearAcousticsSolution bulkModulus density)
    (hbulkModulus : 0 < bulkModulus) (hdensity : 0 < density) :
    0 < Real.sqrt (bulkModulus / density) ∧
      (∀ x t,
        oneWayWaveAt
          (linearAcousticsLeftInvariant system.pressure system.velocity
            density (Real.sqrt (bulkModulus / density)))
          (-Real.sqrt (bulkModulus / density)) x t) ∧
      ∀ {profile : ℝ → ℝ} {profile' : ℝ} x t,
        HasDerivAt profile profile'
          (x + Real.sqrt (bulkModulus / density) * t) →
        oneWayWaveAt
            (travelingWave profile (-Real.sqrt (bulkModulus / density)))
            (-Real.sqrt (bulkModulus / density)) x t ∧
          travelingWave profile (-Real.sqrt (bulkModulus / density)) x t =
            profile (x + Real.sqrt (bulkModulus / density) * t) := by
  have hratio : 0 < bulkModulus / density :=
    div_pos hbulkModulus hdensity
  refine ⟨Real.sqrt_pos.2 hratio, ?_, ?_⟩
  · intro x t
    exact linearAcousticsLeftInvariant_isLinearAdvectionSolutionAt
      system.pressure system.velocity bulkModulus density
      (Real.sqrt (bulkModulus / density)) x t system.density_ne_zero
      (acousticMaterialIdentity hbulkModulus hdensity)
      (system.satisfies x t)
  · intro profile profile' x t hprofile
    constructor
    · exact travelingWave_isLinearAdvectionSolutionAt
        (-Real.sqrt (bulkModulus / density)) x t (by
          simpa [neg_mul] using hprofile)
    · simp [travelingWave]

/-- The two acoustic characteristic variables satisfy scalar one-way wave
equations with the opposite speeds `+c` and `-c`. -/
theorem acousticsTwoWaveDecomposition
    {bulkModulus density : ℝ}
    (system : LinearAcousticsSolution bulkModulus density)
    (hbulkModulus : 0 < bulkModulus) (hdensity : 0 < density) :
    ∀ x t,
      oneWayWaveAt
          (linearAcousticsRightInvariant system.pressure system.velocity
            density (Real.sqrt (bulkModulus / density)))
          (Real.sqrt (bulkModulus / density)) x t ∧
        oneWayWaveAt
          (linearAcousticsLeftInvariant system.pressure system.velocity
            density (Real.sqrt (bulkModulus / density)))
          (-Real.sqrt (bulkModulus / density)) x t := by
  intro x t
  exact ⟨(acousticsRightMode system hbulkModulus hdensity).2 x t,
    (acousticsLeftMode system hbulkModulus hdensity).2.1 x t⟩

end NumStability

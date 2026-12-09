/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.LocalNumericalFlux
import Mathlib.Topology.Continuous
import Mathlib.Analysis.Normed.Group.Real

/-!
# Constant-state consistency

The source requires a two-state numerical flux to agree with the physical
flux when both arguments are the same constant state. This condition applies
to a proposed numerical flux; it is not true of every arbitrary function.
-/

open Filter
open scoped Topology

namespace NumStability

/-- The equal-state condition for a two-state numerical flux. -/
def IsConsistentFlux {m : ℕ}
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ state, numericalFlux state state = physicalFlux state

/-- stated for every constant state of a flux satisfying
the consistency condition. -/
theorem consistentFlux_eq_physicalFlux_on_equal_states {m : ℕ}
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hconsistent : IsConsistentFlux physicalFlux numericalFlux)
    (state : Fin m → ℝ) :
    numericalFlux state state = physicalFlux state :=
  hconsistent state

/-- A consistent two-state flux preserves a spatially constant state under
the conservative three-point update. -/
theorem consistent_constantStep {m : ℕ}
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hconsistent : IsConsistentFlux physicalFlux numericalFlux)
    (timeStep cellWidth : ℝ) (state : Fin m → ℝ) (i : ℤ) :
    finiteVolumeUpdate timeStep cellWidth (fun _ => state)
      (localInterfaceFlux numericalFlux (fun _ => state)) i = state := by
  simp [finiteVolumeUpdate, conservativeFluxDifferenceUpdateInt,
    localInterfaceFlux, hconsistent state]

/-- Under, joint continuity at the equal reference pair gives
    the paired numerical-flux limit stated on. -/
theorem IsConsistentFlux.tendsto_diagonal_of_continuousAt
    {m : ℕ}
    {physicalFlux : (Fin m → ℝ) → (Fin m → ℝ)}
    {numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {reference : Fin m → ℝ}
    (hconsistent : IsConsistentFlux physicalFlux numericalFlux)
    (hcontinuous : ContinuousAt
      (fun p : (Fin m → ℝ) × (Fin m → ℝ) => numericalFlux p.1 p.2)
      (reference, reference)) :
    Tendsto (fun p : (Fin m → ℝ) × (Fin m → ℝ) => numericalFlux p.1 p.2)
      (𝓝 (reference, reference)) (𝓝 (physicalFlux reference)) := by
  have hdiagonal := hconsistent reference
  simpa [hdiagonal] using hcontinuous.tendsto

end NumStability

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.DiffusionFlux
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.FluxDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit diffusion update

Substituting the two neighboring diffusion interface fluxes into the
conservative update yields. A constant interface coefficient gives the
standard centered second difference.
-/

namespace NumStability

/-- Conservative forward-time update using the diffusion flux at
the left and right faces of cell `i`. -/
noncomputable def explicitDiffusionStep
    (timeStep cellWidth : ℝ)
    (interfaceDiffusivity cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  conservativeFluxDifferenceUpdateInt (timeStep / cellWidth) cellAverage
    (diffusionInterfaceFlux interfaceDiffusivity cellAverage cellWidth) i

/-- Expanded variable-coefficient explicit diffusion formula. -/
theorem explicitDiffusionStep_eq_weighted_difference
    (timeStep cellWidth : ℝ)
    (interfaceDiffusivity cellAverage : ℤ → ℝ) (i : ℤ)
    (hwidth : 0 < cellWidth) :
    explicitDiffusionStep timeStep cellWidth
        interfaceDiffusivity cellAverage i =
      cellAverage i + timeStep / cellWidth ^ 2 *
        (interfaceDiffusivity (i + 1) *
            (cellAverage (i + 1) - cellAverage i) -
          interfaceDiffusivity i *
            (cellAverage i - cellAverage (i - 1))) := by
  have hne : cellWidth ≠ 0 := ne_of_gt hwidth
  simp only [explicitDiffusionStep,
    conservativeFluxDifferenceUpdateInt, smul_eq_mul,
    diffusionInterfaceFlux, ConservationLaws.fickFlux,
    add_sub_cancel_right]
  field_simp
  ring

/-- With constant diffusivity, is the centered second-difference
update. -/
theorem explicitDiffusionStep_eq_constant_diffusivity_stencil
    (timeStep cellWidth diffusivity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (hwidth : 0 < cellWidth) :
    explicitDiffusionStep timeStep cellWidth
        (fun _ => diffusivity) cellAverage i =
      cellAverage i + timeStep * diffusivity / cellWidth ^ 2 *
        (cellAverage (i - 1) - 2 * cellAverage i + cellAverage (i + 1)) := by
  rw [explicitDiffusionStep_eq_weighted_difference timeStep cellWidth _ cellAverage i hwidth]
  ring

end NumStability

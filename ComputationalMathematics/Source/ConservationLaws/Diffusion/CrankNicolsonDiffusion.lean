/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.DiffusionFlux
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.FluxDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Crank–Nicolson diffusion flux and

The interface flux averages the spatially centered Fick fluxes from the old
and new levels. The equation is implicit in the new cell values; the algebra
below does not assert existence or stability of a solution.
-/

namespace NumStability

/-- The interface flux halfway between time levels, formed by averaging the
two discrete diffusion fluxes of the relation. -/
noncomputable def crankNicolsonInterfaceFlux
    (interfaceDiffusivity : ℤ → ℝ) (cellWidth : ℝ)
    (before after : ℤ → ℝ) (i : ℤ) : ℝ :=
  (diffusionInterfaceFlux interfaceDiffusivity before cellWidth i +
    diffusionInterfaceFlux interfaceDiffusivity after cellWidth i) / 2

/-- The time-centered flux, with one shared interface
coefficient at both time levels. -/
theorem crankNicolson_flux
    (interfaceDiffusivity : ℤ → ℝ) (cellWidth : ℝ)
    (before after : ℤ → ℝ) (i : ℤ) (hwidth : 0 < cellWidth) :
    crankNicolsonInterfaceFlux interfaceDiffusivity cellWidth
        before after i =
      -(1 / (2 * cellWidth)) *
        (interfaceDiffusivity i * (before i - before (i - 1)) +
          interfaceDiffusivity i * (after i - after (i - 1))) := by
  have hne : cellWidth ≠ 0 := ne_of_gt hwidth
  simp only [crankNicolsonInterfaceFlux,
    diffusionInterfaceFlux, ConservationLaws.fickFlux]
  field_simp
  ring

/-- The implicit conservative update using the time-centered interface flux. -/
def IsCrankNicolsonStep
    (timeStep cellWidth : ℝ) (interfaceDiffusivity before after : ℤ → ℝ) : Prop :=
  0 < cellWidth ∧ ∀ i,
    after i = conservativeFluxDifferenceUpdateInt (timeStep / cellWidth)
      before
      (crankNicolsonInterfaceFlux interfaceDiffusivity cellWidth before after) i

/-- The conservative time-centered update expands to the right side of the
implicit diffusion. -/
theorem crankNicolson_update_eq
    (timeStep cellWidth : ℝ) (interfaceDiffusivity before after : ℤ → ℝ)
    (i : ℤ) (hwidth : 0 < cellWidth) :
    conservativeFluxDifferenceUpdateInt (timeStep / cellWidth) before
        (crankNicolsonInterfaceFlux interfaceDiffusivity cellWidth before after) i =
      before i + timeStep / (2 * cellWidth ^ 2) *
        (interfaceDiffusivity (i + 1) * (before (i + 1) - before i) -
          interfaceDiffusivity i * (before i - before (i - 1)) +
          interfaceDiffusivity (i + 1) * (after (i + 1) - after i) -
          interfaceDiffusivity i * (after i - after (i - 1))) := by
  have hne : cellWidth ≠ 0 := ne_of_gt hwidth
  simp only [conservativeFluxDifferenceUpdateInt, smul_eq_mul,
    crankNicolsonInterfaceFlux,
    diffusionInterfaceFlux, ConservationLaws.fickFlux,
    add_sub_cancel_right]
  field_simp
  ring

/-- The result is exactly the conservative update with the
Crank–Nicolson flux, for positive cell width. -/
theorem crankNicolsonDiffusionIff
    (timeStep cellWidth : ℝ) (interfaceDiffusivity before after : ℤ → ℝ)
    (hwidth : 0 < cellWidth) :
    IsCrankNicolsonStep timeStep cellWidth
        interfaceDiffusivity before after ↔
      ∀ i, after i = before i + timeStep / (2 * cellWidth ^ 2) *
        (interfaceDiffusivity (i + 1) * (before (i + 1) - before i) -
          interfaceDiffusivity i * (before i - before (i - 1)) +
          interfaceDiffusivity (i + 1) * (after (i + 1) - after i) -
          interfaceDiffusivity i * (after i - after (i - 1))) := by
  simp only [IsCrankNicolsonStep, hwidth, true_and,
    crankNicolson_update_eq timeStep cellWidth
      interfaceDiffusivity before after _ hwidth]

end NumStability

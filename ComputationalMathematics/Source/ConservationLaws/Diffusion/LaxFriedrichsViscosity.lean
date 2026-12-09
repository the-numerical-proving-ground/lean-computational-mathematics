/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.CenteredAndLaxFriedrichsFlux
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Viscosity in the Lax–Friedrichs flux

The correction in the relation is the diffusion flux with coefficient
`beta = dx²/(2 dt)`. At a fixed positive mesh ratio `dt/dx`, this
coefficient tends to zero linearly with the cell width.
-/

namespace NumStability

/-- Artificial diffusion coefficient read from the relation. -/
noncomputable def laxFriedrichsViscosity
    (timeStep cellWidth : ℝ) : ℝ :=
  cellWidth ^ 2 / (2 * timeStep)

/-- The Lax–Friedrichs correction is exactly a discrete diffusion flux
with coefficient `dx²/(2dt)`. -/
theorem laxFriedrichsFlux_eq_viscous
    {m : ℕ} (timeStep cellWidth : ℝ)
    (hwidth : 0 < cellWidth)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (left right : Fin m → ℝ) :
    laxFriedrichsFlux timeStep cellWidth
        physicalFlux left right =
      centeredFlux physicalFlux left right -
        (laxFriedrichsViscosity timeStep cellWidth /
          cellWidth) • (right - left) := by
  have hne : cellWidth ≠ 0 := ne_of_gt hwidth
  have hcoeff : cellWidth / (2 * timeStep) =
      laxFriedrichsViscosity timeStep cellWidth / cellWidth := by
    by_cases htime : timeStep = 0
    · subst timeStep
      simp [laxFriedrichsViscosity]
    · simp only [laxFriedrichsViscosity]
      field_simp [hne, htime]
  unfold laxFriedrichsFlux
  rw [hcoeff]

/-- At fixed positive ratio `dt/dx=r`, the artificial diffusion
coefficient is `dx/(2r)`. -/
theorem laxFriedrichsViscosity_fixedRatio
    (ratio cellWidth : ℝ)
    (hratio : 0 < ratio) (hwidth : 0 < cellWidth) :
    laxFriedrichsViscosity (ratio * cellWidth) cellWidth =
      cellWidth / (2 * ratio) := by
  have hrne : ratio ≠ 0 := ne_of_gt hratio
  have hwne : cellWidth ≠ 0 := ne_of_gt hwidth
  unfold laxFriedrichsViscosity
  field_simp

/-- Under any positive-width refinement with fixed positive mesh ratio,
the viscosity coefficient tends to zero. -/
theorem laxFriedrichsViscosity_tendsto_zero
    (ratio : ℝ) (hratio : 0 < ratio)
    (cellWidth : ℕ → ℝ)
    (hwidth : ∀ n, 0 < cellWidth n)
    (hrefine : Filter.Tendsto cellWidth Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => laxFriedrichsViscosity
        (ratio * cellWidth n) (cellWidth n))
      Filter.atTop (nhds 0) := by
  have hlimit : Filter.Tendsto
      (fun n => cellWidth n / (2 * ratio))
      Filter.atTop (nhds 0) := by
    simpa only [zero_div] using hrefine.div_const (2 * ratio)
  have hfun :
      (fun n => laxFriedrichsViscosity
        (ratio * cellWidth n) (cellWidth n)) =
        (fun n => cellWidth n / (2 * ratio)) := by
    funext n
    exact laxFriedrichsViscosity_fixedRatio ratio
      (cellWidth n) hratio (hwidth n)
  rw [hfun]
  exact hlimit

end NumStability

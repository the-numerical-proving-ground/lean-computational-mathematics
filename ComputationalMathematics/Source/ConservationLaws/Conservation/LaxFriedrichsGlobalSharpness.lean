/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.LaxFriedrichsOrderWitness

/-!
# Fixed-horizon first-order Lax–Friedrichs error witness

For the stationary zero-flux equation, a quadratic exact profile gains
one squared cell width per Lax–Friedrichs step. The error accumulated
over a fixed physical time is exactly proportional to the width.
-/

namespace NumStability

/-- At zero physical flux, adding a constant to all old cell averages
adds that constant to the Lax–Friedrichs update. -/
theorem scalarLaxFriedrichs_zeroFlux_add_const
    (old : ℤ → ℝ) (constant : ℝ) (i : ℤ) :
    scalarLaxFriedrichsStep 0
      (fun j => old j + constant) i =
    scalarLaxFriedrichsStep 0 old i + constant := by
  simp only [scalarLaxFriedrichsStep]
  ring

/-- Each zero-flux Lax–Friedrichs step adds one squared cell width to
the stationary quadratic exact cell averages. -/
theorem scalarLaxFriedrichs_zeroFlux_quadratic_step
    (width : ℝ) (i : ℤ) :
    scalarLaxFriedrichsStep 0
      (quadraticCellAverage width) i =
    quadraticCellAverage width i + width ^ 2 := by
  have h := laxFriedrichs_quadraticAdvectionDefect 0 width i
  have h' : scalarLaxFriedrichsStep 0
      (quadraticCellAverage width) i -
        quadraticCellAverage width i = width ^ 2 := by
    simpa [quadraticCellAverage] using h
  linarith

/-- The quadratic stationary-data error accumulates exactly over any
number of zero-flux Lax–Friedrichs steps. -/
theorem scalarLaxFriedrichs_zeroFlux_quadratic_iterate
    (width : ℝ) (steps : ℕ) (i : ℤ) :
    ((scalarLaxFriedrichsStep 0)^[steps]
      (quadraticCellAverage width)) i =
    quadraticCellAverage width i + (steps : ℝ) * width ^ 2 := by
  induction steps generalizing i with
  | zero => simp
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      have hstate :
          ((scalarLaxFriedrichsStep 0)^[steps]
            (quadraticCellAverage width)) =
          fun j => quadraticCellAverage width j +
            (steps : ℝ) * width ^ 2 := by
        funext j
        exact ih j
      rw [hstate,
        scalarLaxFriedrichs_zeroFlux_add_const,
        scalarLaxFriedrichs_zeroFlux_quadratic_step]
      push_cast
      ring

/-- If the time step is `ratio * width` and `steps` reach a fixed
horizon, the actual solution error on this smooth stationary profile
is exactly `(horizon / ratio) * width`. -/
theorem scalarLaxFriedrichs_zeroFlux_quadratic_fixedHorizonError
    (ratio width horizon : ℝ) (steps : ℕ) (i : ℤ)
    (hratio : 0 < ratio)
    (hhorizon : (steps : ℝ) * (ratio * width) = horizon) :
    ((scalarLaxFriedrichsStep 0)^[steps]
      (quadraticCellAverage width)) i -
        quadraticCellAverage width i =
      (horizon / ratio) * width := by
  rw [scalarLaxFriedrichs_zeroFlux_quadratic_iterate]
  rw [← hhorizon]
  have hrne : ratio ≠ 0 := ne_of_gt hratio
  field_simp
  ring

/-- The fixed-horizon error divided by the cell width is the
mesh-independent number `horizon / ratio`. -/
theorem scalarLaxFriedrichs_zeroFlux_quadratic_fixedHorizonRate
    (ratio width horizon : ℝ) (steps : ℕ) (i : ℤ)
    (hratio : 0 < ratio) (hwidth : 0 < width)
    (hhorizon : (steps : ℝ) * (ratio * width) = horizon) :
    (((scalarLaxFriedrichsStep 0)^[steps]
      (quadraticCellAverage width)) i -
        quadraticCellAverage width i) / width =
      horizon / ratio := by
  rw [scalarLaxFriedrichs_zeroFlux_quadratic_fixedHorizonError
    ratio width horizon steps i hratio hhorizon]
  field_simp

end NumStability

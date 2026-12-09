/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.LaxFriedrichsViscosity
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.UpwindWavePropagation
import Mathlib.Tactic.Linarith

/-!
# Signed-speed numerical diffusion comparison

The existing signed upwind interface flux has viscosity coefficient
`abs speed * width / 2`. On positive meshes the existing Lax-Friedrichs
coefficient is at least this large under CFL, and strictly larger below
the CFL limit. The reciprocal leading coefficient uses its
explicit signed Courant convention and requires nonzero speed.
-/

namespace NumStability

theorem signedUpwindInterfaceFlux_eq_viscous
    (speed width : ℝ) (old : ℤ → ℝ) (i : ℤ) (hwidth : 0 < width) :
    signedUpwindInterfaceFlux speed old i =
      speed * (old (i - 1) + old i) / 2 -
        (|speed| * width / 2) / width * (old i - old (i - 1)) := by
  have hw : width ≠ 0 := ne_of_gt hwidth
  by_cases hs : 0 ≤ speed
  · simp only [signedUpwindInterfaceFlux, positiveVelocity,
      negativeVelocity, max_eq_left hs, min_eq_right hs, abs_of_nonneg hs]
    field_simp
    ring
  · have hs' : speed ≤ 0 := (lt_of_not_ge hs).le
    simp only [signedUpwindInterfaceFlux, positiveVelocity,
      negativeVelocity, max_eq_right hs', min_eq_left hs', abs_of_nonpos hs']
    field_simp
    ring

theorem laxFriedrichsViscosity_sub_upwind
    (speed ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width) :
    laxFriedrichsViscosity (ratio * width) width - |speed| * width / 2 =
      (1 - |speed * ratio|) * width / (2 * ratio) := by
  rw [laxFriedrichsViscosity_fixedRatio ratio width hratio hwidth,
    abs_mul, abs_of_pos hratio]
  field_simp

theorem upwindViscosity_le_laxFriedrichs
    (speed ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width)
    (hcfl : |speed * ratio| ≤ 1) :
    |speed| * width / 2 ≤ laxFriedrichsViscosity (ratio * width) width := by
  have h := laxFriedrichsViscosity_sub_upwind speed ratio width hratio hwidth
  have hn : 0 ≤ (1 - |speed * ratio|) * width / (2 * ratio) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hcfl) hwidth.le) (by positivity)
  linarith

theorem upwindViscosity_lt_laxFriedrichs
    (speed ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width)
    (hcfl : |speed * ratio| < 1) :
    |speed| * width / 2 < laxFriedrichsViscosity (ratio * width) width := by
  have h := laxFriedrichsViscosity_sub_upwind speed ratio width hratio hwidth
  have hp : 0 < (1 - |speed * ratio|) * width / (2 * ratio) :=
    div_pos (mul_pos (sub_pos.mpr hcfl) hwidth) (by positivity)
  linarith

theorem laxFriedrichs_advectionLeadingCoefficient_reciprocal
    (speed ratio width : ℝ) (hspeed : speed ≠ 0) (hratio : 0 < ratio) :
    (1 - (speed * ratio) ^ 2) / (2 * ratio) * width =
      speed * width / 2 * (1 / (speed * ratio) - speed * ratio) := by
  field_simp [hspeed, ne_of_gt hratio]

end NumStability

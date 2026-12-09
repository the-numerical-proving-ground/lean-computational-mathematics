/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.LaxFriedrichsViscosity
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Artificial diffusion scale of the Lax–Friedrichs flux

The coefficient of the diffusion interpretation following is
`width² / (2 * timeStep)`. It vanishes when the positive time-to-width ratio
is fixed and the width tends to zero. At a parabolic time scale proportional
to width squared, the coefficient instead remains constant.
-/

namespace NumStability

/-- The artificial diffusion coefficient identified beside. -/
noncomputable def laxFriedrichs_artificialDiffusivity
    (timeStep width : ℝ) : ℝ :=
  laxFriedrichsViscosity timeStep width

/-- A fixed positive time-to-width ratio makes the coefficient linear in
the cell width. -/
theorem laxFriedrichs_artificialDiffusivity_fixedRatio
    (ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width) :
    laxFriedrichs_artificialDiffusivity
      (ratio * width) width = width / (2 * ratio) := by
  exact laxFriedrichsViscosity_fixedRatio ratio width hratio hwidth

/-- The fixed-ratio artificial diffusion coefficient is positive on
every positive grid width. -/
theorem laxFriedrichs_artificialDiffusivity_pos
    (ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width) :
    0 < laxFriedrichs_artificialDiffusivity
      (ratio * width) width := by
  rw [laxFriedrichs_artificialDiffusivity_fixedRatio
    ratio width hratio hwidth]
  exact div_pos hwidth (mul_pos (by norm_num) hratio)

/-- At a fixed positive time-to-width ratio, the artificial diffusion
coefficient vanishes on a shrinking positive-width family. -/
theorem laxFriedrichs_artificialDiffusivity_tendsto_zero
    (ratio : ℝ) (width : ℕ → ℝ)
    (hratio : 0 < ratio) (hwidth : ∀ n, 0 < width n)
    (hlimit : Filter.Tendsto width Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => laxFriedrichs_artificialDiffusivity
        (ratio * width n) (width n))
      Filter.atTop (nhds 0) := by
  simpa only [laxFriedrichs_artificialDiffusivity] using
    laxFriedrichsViscosity_tendsto_zero ratio hratio width hwidth hlimit

/-- On a time scale proportional to width squared, the artificial
diffusion coefficient stays constant for each nonzero width. -/
theorem laxFriedrichs_artificialDiffusivity_parabolicRatio
    (ratio width : ℝ) (hratio : ratio ≠ 0) (hwidth : width ≠ 0) :
    laxFriedrichs_artificialDiffusivity
      (ratio * width ^ 2) width = 1 / (2 * ratio) := by
  unfold laxFriedrichs_artificialDiffusivity laxFriedrichsViscosity
  field_simp

end NumStability

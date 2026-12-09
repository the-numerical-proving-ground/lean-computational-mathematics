/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.LaxFriedrichsNonlinearAccuracy
import ComputationalMathematics.Source.ConservationLaws.Conservation.CenteredAndLaxFriedrichsFlux

/-!
# The periodic nonlinear stencil as

Each periodic step at a cell depends only on its two neighbors. Those
neighbors can be supplied to the integer-indexed equation
finite-volume update, including at the wraparound cells.
-/

namespace NumStability

/-- The periodic nonlinear scalar Lax–Friedrichs step is exactly the
source's integer-indexed conservative update on the two selected
neighbor states. -/
theorem periodicNonlinearLaxFriedrichs_eq_three_point_stencil
    (n : ℕ) [NeZero n] (flux : ℝ → ℝ)
    (ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width)
    (u : ZMod n → ℝ) (i : ZMod n) :
    let old : ℤ → Fin 1 → ℝ := fun j _ =>
      if j = -1 then u (i - 1) else u (i + 1)
    periodicNonlinearLaxFriedrichsStep n flux ratio u i =
      finiteVolumeUpdate (ratio * width) width old
        (localInterfaceFlux
          (laxFriedrichsFlux (ratio * width) width
            (fun state (_ : Fin 1) => flux (state 0))) old) 0 0 := by
  dsimp only
  rw [laxFriedrichsFlux_update_eq_average_sub_flux_difference (ratio * width) width
    (fun state (_ : Fin 1) => flux (state 0))
    (fun j (_ : Fin 1) => if j = -1 then u (i - 1) else u (i + 1))
    0 0 (mul_pos hratio hwidth) hwidth]
  simp only [zero_sub, zero_add, ite_true]
  have hnot : (1 : ℤ) ≠ -1 := by norm_num
  simp only [hnot, ↓reduceIte]
  have hne : width ≠ 0 := ne_of_gt hwidth
  have hcoef : ratio * width / (2 * width) = ratio / 2 := by
    field_simp
  rw [hcoef]
  rfl

end NumStability

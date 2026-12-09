/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.CellIntegralBalanceTarget

/-!
# Cellwise integral balance

This is the ordered-cell instance of the integral conservation law. The flux
entering at the left interface has positive sign; the flux leaving at the
right interface has negative sign.
-/

open MeasureTheory
open scoped Interval

namespace NumStability

/-- The integral conservation law gives the printed cell balance. -/
theorem integralBalance
    {m : ℕ} (interface : ℤ → ℝ)
    (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ))
    (i : ℤ) (t : ℝ) :
    cellIntegralBalanceTarget interface q flux i t := by
  intro hcell hsolution
  have hIntegral :
      (fun τ : ℝ => ∫ x in finiteVolumeCell interface i, q x τ) =
        (fun τ : ℝ => ∫ x in (interface (i - 1))..(interface i), q x τ) := by
    funext τ
    simp only [finiteVolumeCell]
    rw [intervalIntegral.integral_of_le hcell.le, integral_Ioc_eq_integral_Ioo]
  rw [hIntegral]
  exact (hsolution (interface (i - 1)) (interface i) t).2

end NumStability

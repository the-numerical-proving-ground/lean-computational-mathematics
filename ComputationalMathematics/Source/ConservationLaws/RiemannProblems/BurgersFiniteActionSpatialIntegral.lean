/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionPotentialRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spatial integrals of the actual variational velocity

The actual spatial Lipschitz potential is absolutely continuous on every finite
interval. Its almost-everywhere derivative is the same selected velocity, so
the fundamental theorem of calculus computes its genuine spatial integral.
No time-evolution balance or rectangle-to-distribution implication is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Interval

namespace NumStability

theorem burgersFiniteActionVelocity_spatial_integral {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time left right : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    IntervalIntegrable (fun x => burgersFiniteActionVelocity old origin width x time)
      volume left right ∧
      (∫ x in left..right, burgersFiniteActionVelocity old origin width x time) =
        burgersFiniteActionPotential old origin width right time -
          burgersFiniteActionPotential old origin width left time := by
  have hac := (burgersFiniteActionPotential_spatial_lipschitz old origin width time
    hwidth htime).lipschitzOnWith (s := Set.uIcc left right) |>.absolutelyContinuousOnInterval
  have heq : (fun x => deriv (fun z =>
      burgersFiniteActionPotential old origin width z time) x) =ᵐ[volume]
      (fun x => burgersFiniteActionVelocity old origin width x time) := by
    filter_upwards [burgersFiniteActionPotential_spatial_ae_hasDerivAt
      old origin width time hwidth htime] with x hx
    exact hx.deriv
  refine ⟨hac.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae heq), ?_⟩
  calc
    _ = ∫ x in left..right, deriv
        (fun z => burgersFiniteActionPotential old origin width z time) x :=
      (intervalIntegral.integral_congr_ae (heq.mono (fun _ h _ => h))).symm
    _ = _ := hac.integral_deriv_eq_sub

end NumStability

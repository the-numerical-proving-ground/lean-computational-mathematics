/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.Calculus.QuadraticLowerBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Coercivity and Gaussian envelopes from positive curvature

A positive pointwise second-derivative lower bound controls a potential below
by a quadratic and its exponential above by a Gaussian radial kernel. The
bounds hold in arbitrary real normed spaces and require no continuity of second
derivatives or finite-dimensional assumption.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace NumStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive curvature bounds the potential below by an explicit quadratic. -/
theorem positive_curvature_coercive (U : E → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) (x : E) :
    κ / 4 * ‖x‖ ^ 2 - (‖fderiv ℝ U 0‖ ^ 2 / κ - U 0) ≤ U x := by
  have hquad := NumStability.quadratic_lower_bound_of_second_fderiv U κ hU hDU hκ 0 x
  simp only [zero_add] at hquad
  have hlin : - (‖fderiv ℝ U 0‖ * ‖x‖) ≤ fderiv ℝ U 0 x :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using (fderiv ℝ U 0).le_opNorm x)).1
  have hid : (κ * ‖x‖ / 2 - ‖fderiv ℝ U 0‖) ^ 2 / κ =
      κ / 4 * ‖x‖ ^ 2 + ‖fderiv ℝ U 0‖ ^ 2 / κ - ‖fderiv ℝ U 0‖ * ‖x‖ := by
    field_simp
    ring
  have hnonneg := div_nonneg (sq_nonneg (κ * ‖x‖ / 2 - ‖fderiv ℝ U 0‖)) hk.le
  rw [hid] at hnonneg
  linarith

/-- The potential density admits an explicit Gaussian upper envelope. -/
theorem positive_curvature_gaussian_envelope (U : E → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) (x : E) :
    Real.exp (- U x) ≤ Real.exp (‖fderiv ℝ U 0‖ ^ 2 / κ - U 0) *
      Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := positive_curvature_coercive U κ hk hU hDU hκ x
  linarith

end NumStability

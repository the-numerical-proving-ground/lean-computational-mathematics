import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results
import ComputationalMathematics.Analysis.FloatingPointArithmetic.TrigonometricCancellation.Core

-- Analysis/TrigCancellation.lean
--
-- Exact trigonometric cancellation algebra for,.










namespace NumStability

/-!
# Trigonometric Cancellation Algebra

This module proves the cancellation-avoiding rewrites of, second
edition,. The general analysis is in the trigonometric
cancellation core.
-/














-- ============================================================
--   scaled target and cancellation-amplification bounds
-- ============================================================



























































































































































-- ============================================================
--   finite round-to-even trigonometric routine wrappers
-- ============================================================







































































































































-- ============================================================
--   cancellation-avoiding rewrites
-- ============================================================
















/-- rewrite `sin x - sin y` when `x ≈ y`. -/
theorem cancellationRewrite_sin_sub_sin (x y : ℝ) :
    Real.sin x - Real.sin y =
      2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  rw [Real.sin_sub_sin]
  ring

/-- factor `x^2-y^2` when `x ≈ y`. -/
theorem cancellationRewrite_sq_sub_sq (x y : ℝ) :
    x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
  ring

/-- rewrite `(1-cos x)/sin x` near `x = 0`. -/
theorem cancellationRewrite_one_sub_cos_div_sin (x : ℝ)
    (hsin : Real.sin x ≠ 0) (hcos : 1 + Real.cos x ≠ 0) :
    (1 - Real.cos x) / Real.sin x = Real.sin x / (1 + Real.cos x) := by
  field_simp [hsin, hcos]
  have h : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    have hmain := Real.sin_sq_add_cos_sq x
    linarith
  rw [h]
  ring

/-- first exact radicand rewrite for the law-of-cosines
expression when `a ≈ b` and `theta` is small. -/
theorem cancellationRewrite_lawOfCosines_radicand_sub_rewrite (a b theta : ℝ) :
    a ^ 2 + b ^ 2 - 2 * a * b * Real.cos theta =
      (a - b) ^ 2 + 2 * a * b * (1 - Real.cos theta) := by
  ring

/-- half-angle radicand rewrite for the law-of-cosines
expression when `a ≈ b` and `theta` is small. -/
theorem cancellationRewrite_lawOfCosines_radicand_halfAngle (a b theta : ℝ) :
    a ^ 2 + b ^ 2 - 2 * a * b * Real.cos theta =
      (a - b) ^ 2 + 4 * a * b * (Real.sin (theta / 2)) ^ 2 := by
  calc
    a ^ 2 + b ^ 2 - 2 * a * b * Real.cos theta
        = (a - b) ^ 2 + 2 * a * b * (1 - Real.cos theta) := by
      ring
    _ = (a - b) ^ 2 + 4 * a * b * (Real.sin (theta / 2)) ^ 2 := by
      rw [one_sub_cos_eq_two_sin_sq_half theta]
      ring

/-- square-root form of the law-of-cosines half-angle rewrite. -/
theorem cancellationRewrite_lawOfCosines_sqrt_halfAngle (a b theta : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos theta) =
      Real.sqrt ((a - b) ^ 2 + 4 * a * b * (Real.sin (theta / 2)) ^ 2) := by
  congr 1
  exact cancellationRewrite_lawOfCosines_radicand_halfAngle a b theta

end NumStability

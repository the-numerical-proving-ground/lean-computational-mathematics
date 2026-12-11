import ComputationalMathematics.Analysis.Convex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Opposite Lipschitz tilts of strongly convex potentials

The curvature penalty absorbs the difference of a Lipschitz function at two
points, giving an explicit midpoint comparison for the actual exponential tilts.
-/
noncomputable section
open Set
open scoped NNReal
namespace NumStability.StrongConvexTilt

/-- The scalar quadratic inequality that absorbs a Lipschitz tilt into curvature. -/
lemma young_curvature (κ a b : ℝ) (hκ : 0 < κ) :
    a * b / 2 ≤ κ * b ^ 2 / 8 + a ^ 2 / (2 * κ) := by
  apply (mul_le_mul_iff_right₀ hκ).mp
  have heq : κ * (a ^ 2 / (2 * κ)) = a ^ 2 / 2 := by field_simp
  rw [mul_add, heq]
  nlinarith [sq_nonneg (κ * b - 2 * a)]

/-- Strong convexity and a Lipschitz bound give the exact midpoint comparison for opposite exponential tilts. -/
lemma tilted_density_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U f : E → ℝ) (κ : ℝ) (hκ : 0 < κ) (hU : StrongConvexOn univ κ U)
    (L : ℝ≥0) (hf : LipschitzWith L f) (lam : ℝ) (x y : E) :
    Real.sqrt (Real.exp (lam * f x - U x) * Real.exp (-lam * f y - U y)) ≤
      Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / (2 * κ) - U ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
  have hc := hU.2 (mem_univ x) (mem_univ y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hc
  have hlip : |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm] using! hf.dist_le_mul x y
  have hmul : lam * (f x - f y) ≤ |lam| * ((L : ℝ) * ‖x - y‖) := by
    calc
      _ ≤ |lam * (f x - f y)| := le_abs_self _
      _ = |lam| * |f x - f y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  have hy := young_curvature κ (|lam| * (L : ℝ)) ‖x - y‖ hκ
  simp only [mul_pow, sq_abs] at hy
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith

end NumStability.StrongConvexTilt

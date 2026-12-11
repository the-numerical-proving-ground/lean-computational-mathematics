import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential interpolation from strong convexity

Exponentiating the strong-convexity inequality gives its exact multiplicative
penalty for exp(-U). A nonnegative convexity modulus also gives the ordinary
log-concavity inequality. Both statements retain zero weights, boundary points
and arbitrary real normed spaces.
-/

noncomputable section
namespace NumStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong convexity gives the exact multiplicative interpolation penalty. -/
theorem exp_neg_interpolation_of_strongConvexOn
    {s : Set E} {U : E → ℝ} {κ : ℝ} (hU : StrongConvexOn s κ U)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (-U x) ^ a * Real.exp (-U y) ^ b *
      Real.exp (a*b*(κ/2*‖x-y‖^2)) ≤ Real.exp (-U (a • x+b • y)) := by
  have h := hU.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- A nonnegative strong-convexity modulus gives the usual density inequality. -/
theorem exp_neg_logconcave_inequality_of_strongConvexOn
    {s : Set E} {U : E → ℝ} {κ : ℝ} (hU : StrongConvexOn s κ U)
    (hκ : 0 ≤ κ) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Real.exp (-U x) ^ a * Real.exp (-U y) ^ b ≤ Real.exp (-U (a • x+b • y)) := by
  have h := hU.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  have hq : 0 ≤ a*b*(κ/2*‖x-y‖^2) :=
    mul_nonneg (mul_nonneg ha hb)
      (mul_nonneg (div_nonneg hκ (by norm_num)) (sq_nonneg _))
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

end NumStability

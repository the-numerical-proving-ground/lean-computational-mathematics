import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit smooth regularization of the positive part

For positive δ, the concrete function `(sqrt (x² + δ²) + x - δ) / 2`
is smooth, vanishes at zero and has derivative in `[0, 1]`. Its uniform
error from `max x 0` is at most `δ / 2`. These are scalar facts for later
normal-contraction arguments; no property of a completed energy form or
pointwise Markov property is asserted here.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace NumStability.Analysis.SpecialFunctions.SmoothPositivePart

/-- The square-root regularization, normalized to vanish at zero. -/
def regularization (δ x : ℝ) : ℝ :=
  (Real.sqrt (x ^ 2 + δ ^ 2) + x - δ) / 2

private theorem radicand_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < x ^ 2 + δ ^ 2 := by
  nlinarith [sq_nonneg x, sq_pos_of_pos hδ]

private theorem sqrt_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ Real.sqrt (x ^ 2 + δ ^ 2) ∧
      Real.sqrt (x ^ 2 + δ ^ 2) ≤ |x| + δ := by
  constructor
  · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
  · apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg (abs_nonneg x) hδ.le
    · nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) hδ.le]

/-- Positive smoothing parameter gives genuine infinite smoothness everywhere. -/
theorem contDiff_regularization {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (regularization δ) := by
  have hq : ContDiff ℝ ∞ (fun x : ℝ => x ^ 2 + δ ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact (((hq.sqrt (fun x => (radicand_pos hδ x).ne')).add contDiff_id).sub
    contDiff_const).div_const 2

/-- The normalization is literal, rather than a limiting assertion. -/
theorem regularization_zero {δ : ℝ} (hδ : 0 < δ) :
    regularization δ 0 = 0 := by
  simp [regularization, Real.sqrt_sq hδ.le]

/-- Actual scalar differentiation of the concrete square-root formula. -/
theorem hasDerivAt_regularization {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (regularization δ)
      ((x / Real.sqrt (x ^ 2 + δ ^ 2) + 1) / 2) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2 + δ ^ 2) (2 * x) x := by
    simpa only [add_zero] using!
      HasDerivAt.add hpow (hasDerivAt_const x (δ ^ 2))
  have hr : Real.sqrt (x ^ 2 + δ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (radicand_pos hδ x)).ne'
  have hs0 : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + δ ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + δ ^ 2))) x :=
    HasDerivAt.sqrt hp (radicand_pos hδ x).ne'
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + δ ^ 2))
      (x / Real.sqrt (x ^ 2 + δ ^ 2)) x :=
    HasDerivAt.congr_deriv hs0 (by field_simp [hr])
  have ha : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + δ ^ 2) + y)
      (x / Real.sqrt (x ^ 2 + δ ^ 2) + 1) x :=
    HasDerivAt.add hs (hasDerivAt_id x)
  have hb : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + δ ^ 2) + y - δ)
      (x / Real.sqrt (x ^ 2 + δ ^ 2) + 1) x := by
    simpa only [sub_zero] using! HasDerivAt.sub ha (hasDerivAt_const x δ)
  exact HasDerivAt.div_const hb 2

/-- The derivative is a nonnegative contraction factor. -/
theorem deriv_regularization_mem_Icc {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (regularization δ) x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_regularization hδ x).deriv]
  have hr : 0 < Real.sqrt (x ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (radicand_pos hδ x)
  have hx := (abs_le.mp (sqrt_bounds hδ x).1)
  have hlo : -1 ≤ x / Real.sqrt (x ^ 2 + δ ^ 2) := by
    apply (le_div_iff₀ hr).mpr
    nlinarith [hx.1]
  have hhi : x / Real.sqrt (x ^ 2 + δ ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [hx.2]
  constructor <;> linarith

/-- This is the ordinary scalar hypothesis used by actual metric gradient contraction. -/
theorem abs_deriv_regularization_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |deriv (regularization δ) x| ≤ 1 := by
  have h := deriv_regularization_mem_Icc hδ x
  rw [abs_of_nonneg h.1]
  exact h.2

/-- A uniform error bound against the actual positive-part function. -/
theorem regularization_error_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |regularization δ x - max x 0| ≤ δ / 2 := by
  have hb := sqrt_bounds hδ x
  apply abs_le.mpr
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx] at *
    unfold regularization
    constructor <;> linarith [hb.1, hb.2]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', abs_of_nonpos hx'] at *
    unfold regularization
    constructor <;> linarith [hb.1, hb.2]

end NumStability.Analysis.SpecialFunctions.SmoothPositivePart

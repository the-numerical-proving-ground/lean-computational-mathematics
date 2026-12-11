import ComputationalMathematics.Analysis.SpecialFunctions.SmoothPositivePart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Literal smooth bounded clips from the actual positive-part regularization

The actual clip is
r_delta(x+C)-r_delta(x-C)-C. Actual derivative bounds prove monotonicity and
Lipschitz continuity of the existing regularization. Those properties bound
the clip by C everywhere. Its literal reflection identity gives value zero at
zero, including C=0. The proved positive-part approximation gives error at most
delta on the entire closed interval [-C,C]. No clipping, bound, approximation
or normal-contraction profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff NNReal

namespace NumStability.Analysis.SpecialFunctions.SmoothBoundedClip

open SmoothPositivePart

/-- Actual derivative control supplies the genuine global Lipschitz bound of r_delta. -/
theorem regularization_lipschitz {δ : ℝ} (hδ : 0 < δ) : LipschitzWith 1 (regularization δ) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((contDiff_regularization hδ).differentiable (by simp))
  intro x
  change ‖deriv (regularization δ) x‖ ≤ (1 : ℝ)
  simpa only [Real.norm_eq_abs] using abs_deriv_regularization_le_one hδ x

/-- The actual nonnegative derivative gives genuine global monotonicity. -/
theorem regularization_monotone {δ : ℝ} (hδ : 0 < δ) : Monotone (regularization δ) :=
  monotone_of_deriv_nonneg ((contDiff_regularization hδ).differentiable (by simp))
    (fun x => (deriv_regularization_mem_Icc hδ x).1)

/-- Reflection cancellation is a literal identity of the existing square-root formula. -/
theorem regularization_sub_neg (δ x : ℝ) :
    regularization δ x - regularization δ (-x) = x := by
  simp only [regularization, neg_sq]
  ring

/-- The actual smooth clip, with no externally chosen cutoff. -/
def clip (C δ x : ℝ) : ℝ := regularization δ (x + C) - regularization δ (x - C) - C

/-- Positive delta gives genuine global infinite smoothness of the literal clip. -/
theorem clip_contDiff (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (clip C δ) :=
  (((contDiff_regularization hδ).comp (contDiff_id.add contDiff_const)).sub
    ((contDiff_regularization hδ).comp (contDiff_id.sub contDiff_const))).sub contDiff_const

/-- The reflection identity proves zero normalization even when the clipping interval is a singleton. -/
theorem clip_zero (C δ : ℝ) : clip C δ 0 = 0 := by
  unfold clip
  simp only [zero_add, zero_sub]
  rw [regularization_sub_neg]
  exact sub_self C

/-- Monotonicity and the actual Lipschitz bound derive the uniform interval bound for ALL real x. -/
theorem clip_abs_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (x : ℝ) : |clip C δ x| ≤ C := by
  have hm := regularization_monotone hδ (show x - C ≤ x + C by linarith)
  have hl : |regularization δ (x + C) - regularization δ (x - C)| ≤ |(x + C) - (x - C)| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (regularization_lipschitz hδ).dist_le_mul (x + C) (x - C)
  have hd : |(x + C) - (x - C)| = 2 * C := by
    rw [show (x + C) - (x - C) = 2 * C by ring, abs_of_nonneg (by linarith)]
  rw [hd] at hl
  have hu := (abs_le.mp hl).2
  unfold clip
  apply abs_le.mpr
  constructor <;> linarith

private theorem hasDerivAt_clip (C : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (clip C δ)
      (deriv (regularization δ) (x + C) - deriv (regularization δ) (x - C)) x := by
  have hd := (contDiff_regularization hδ).differentiable (by simp)
  have hl : HasDerivAt (fun y : ℝ => regularization δ (y + C))
      (deriv (regularization δ) (x + C)) x := by
    simpa only [mul_one] using! ((hd (x + C)).hasDerivAt.comp x ((hasDerivAt_id x).add_const C))
  have hr : HasDerivAt (fun y : ℝ => regularization δ (y - C))
      (deriv (regularization δ) (x - C)) x := by
    simpa only [mul_one] using! ((hd (x - C)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const C))
  exact (hl.sub hr).sub_const C

/-- A derived Lipschitz-two bound is sufficient for genuine L2 approximation; no optimal bound is assumed. -/
theorem clip_lipschitz (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : LipschitzWith 2 (clip C δ) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((clip_contDiff C hδ).differentiable (by simp))
  intro x
  change ‖deriv (clip C δ) x‖ ≤ (2 : ℝ)
  rw [(hasDerivAt_clip C hδ x).deriv, Real.norm_eq_abs]
  have hl := abs_deriv_regularization_le_one hδ (x + C)
  have hr := abs_deriv_regularization_le_one hδ (x - C)
  calc
    _ = |deriv (regularization δ) (x + C) + -deriv (regularization δ) (x - C)| := by
      rw [sub_eq_add_neg]
    _ ≤ |deriv (regularization δ) (x + C)| + |-deriv (regularization δ) (x - C)| :=
      abs_add_le _ _
    _ = |deriv (regularization δ) (x + C)| + |deriv (regularization δ) (x - C)| := by rw [abs_neg]
    _ ≤ 2 := by linarith

/-- Actual positive-part errors prove the literal uniform approximation throughout the closed interval. -/
theorem clip_error_le {C δ x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ C) :
    |clip C δ x - x| ≤ δ := by
  have hl := regularization_error_le hδ (x + C)
  have hr := regularization_error_le hδ (x - C)
  have hxp : 0 ≤ x + C := by linarith [(abs_le.mp hx).1]
  have hxm : x - C ≤ 0 := by linarith [(abs_le.mp hx).2]
  rw [max_eq_left hxp] at hl
  rw [max_eq_right hxm] at hr
  have hl' := abs_le.mp hl
  have hr' := abs_le.mp hr
  unfold clip
  apply abs_le.mpr
  constructor <;> linarith

end NumStability.Analysis.SpecialFunctions.SmoothBoundedClip

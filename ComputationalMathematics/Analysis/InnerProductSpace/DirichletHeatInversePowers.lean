import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatMultiplier

/-!
# Actual inverse powers of the resolvent heat multiplier

For every positive time, multiplication of the actual heat multiplier by
any inverse power of the spectral variable remains genuinely smooth through
zero. The pinned flat exponential theorem for arbitrary polynomials proves
this directly. Literal cancellation holds for every real spectral variable,
including zero, without a spectral-gap, range or smoothing premise.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace NumStability.Analysis.InnerProductSpace.DirichletHeatInversePowers

open DirichletHeatMultiplier

/-- Literal inverse spectral powers of the already constructed multiplier. -/
def inversePowerMultiplier (k : ℕ) (t r : ℝ) : ℝ := r⁻¹ ^ k * multiplier t r

/-- The genuine flat-polynomial representation, with a nonzero time denominator. -/
theorem inversePowerMultiplier_eq_flat (k : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    inversePowerMultiplier k t r = (Real.exp t / t ^ k) *
      (((r / t)⁻¹) ^ k * expNegInvGlue (r / t)) := by
  have hi : (r / t)⁻¹ = t * r⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hc : (Real.exp t / t ^ k) * t ^ k = Real.exp t :=
    div_mul_cancel₀ _ (pow_ne_zero k ht.ne')
  simp only [inversePowerMultiplier, multiplier, ite_eq_right ht.ne']
  rw [hi, mul_pow]
  calc
    r⁻¹ ^ k * (Real.exp t * expNegInvGlue (r / t)) =
        ((Real.exp t / t ^ k) * t ^ k) *
          (r⁻¹ ^ k * expNegInvGlue (r / t)) := by rw [hc]; ring
    _ = (Real.exp t / t ^ k) *
        ((t ^ k * r⁻¹ ^ k) * expNegInvGlue (r / t)) := by ring

/-- Actual global smoothness, including zero and all nonpositive spectral variables. -/
theorem contDiff_inversePowerMultiplier (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (inversePowerMultiplier k t) := by
  have hc := (expNegInvGlue.contDiff_polynomial_eval_inv_mul
    (n := ⊤) (Polynomial.X ^ k : Polynomial ℝ)).comp (contDiff_id.div_const t)
  have hflat : ContDiff ℝ ∞ (fun r : ℝ =>
      ((r / t)⁻¹) ^ k * expNegInvGlue (r / t)) := by
    simpa only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X] using! hc
  have he : inversePowerMultiplier k t = fun r : ℝ =>
      (Real.exp t / t ^ k) * (((r / t)⁻¹) ^ k * expNegInvGlue (r / t)) :=
    funext (inversePowerMultiplier_eq_flat k ht)
  rw [he]
  exact contDiff_const.mul hflat

/-- Literal spectral cancellation, with the true positive-time zero value. -/
theorem pow_mul_inversePowerMultiplier (k : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    r ^ k * inversePowerMultiplier k t r = multiplier t r := by
  by_cases hr : r = 0
  · subst r
    rw [multiplier_of_nonpos ht le_rfl]
    simp only [inversePowerMultiplier, multiplier_of_nonpos ht le_rfl, mul_zero]
  · unfold inversePowerMultiplier
    calc
      r ^ k * (r⁻¹ ^ k * multiplier t r) = (r * r⁻¹) ^ k * multiplier t r := by
        rw [mul_pow]
        ring
      _ = multiplier t r := by rw [mul_inv_cancel₀ hr, one_pow, one_mul]

/-- On the actual unit spectral interval the inverse-power value is nonnegative. -/
theorem inversePowerMultiplier_nonneg (k : ℕ) (t : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ inversePowerMultiplier k t r :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.1) k) (multiplier_nonneg t r)

end NumStability.Analysis.InnerProductSpace.DirichletHeatInversePowers

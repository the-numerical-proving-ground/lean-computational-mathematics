import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Actual logarithmic monotonicity of reciprocal Euler powers

For a nonnegative parameter a and positive x, the actual derivative of
`x * log (1 + a/x)` is nonnegative by the genuine logarithm inequality.
The ordinary mean value theorem gives monotonicity on the positive half-line.
Exponentiation then gives monotonicity of the positive Euler powers, and
taking their positive inverses gives antitonicity. The natural index is n+1,
so every denominator and exponent is genuinely positive, including n=0/a=0.
This leaf defines no resolvent multiplier and assumes no convergence, Dini,
CFC or Markov profile. Uniform Euler convergence remains separate work.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace NumStability.Analysis.SpecialFunctions.EulerLogMonotonicity

/-- The literal real logarithmic Euler expression on its positive domain. -/
def logEuler (a x : ℝ) : ℝ := x * Real.log (1 + a / x)

private theorem base_pos {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    0 < 1 + a / x := by
  have hq := div_nonneg ha hx.le
  linarith

private theorem base_eq {a x : ℝ} (hx : 0 < x) :
    1 + a / x = (x + a) / x := by
  rw [add_div, div_self hx.ne']

/-- Genuine scalar differentiation of the actual logarithmic formula. -/
theorem hasDerivAt_logEuler {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (logEuler a) (Real.log (1 + a / x) - a / (x + a)) x := by
  have hb := base_pos ha hx
  have hxa : 0 < x + a := add_pos_of_pos_of_nonneg hx ha
  have hd : HasDerivAt (fun y : ℝ => a / y) (-a / x ^ 2) x := by
    simpa only [zero_mul, mul_one, zero_sub] using!
      HasDerivAt.div (hasDerivAt_const x a) (hasDerivAt_id x) hx.ne'
  have hq : HasDerivAt (fun y : ℝ => 1 + a / y) (-a / x ^ 2) x := by
    simpa only [zero_add] using! HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) hd
  have hl : HasDerivAt (fun y : ℝ => Real.log (1 + a / y))
      ((-a / x ^ 2) / (1 + a / x)) x :=
    HasDerivAt.log hq hb.ne'
  have hm : HasDerivAt (logEuler a)
      (Real.log (1 + a / x) + x * ((-a / x ^ 2) / (1 + a / x))) x := by
    simpa only [one_mul] using! HasDerivAt.mul (hasDerivAt_id x) hl
  apply HasDerivAt.congr_deriv hm
  have he : x * ((-a / x ^ 2) / (1 + a / x)) = -a / (x + a) := by
    rw [base_eq hx]
    field_simp [hx.ne', hxa.ne']
  rw [he, sub_eq_add_neg, neg_div]

/-- The logarithm inequality proves the actual scalar derivative is nonnegative. -/
theorem deriv_logEuler_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    0 ≤ deriv (logEuler a) x := by
  rw [(hasDerivAt_logEuler ha hx).deriv]
  have hb := base_pos ha hx
  have hxa : 0 < x + a := add_pos_of_pos_of_nonneg hx ha
  have he : 1 - (1 + a / x)⁻¹ = a / (x + a) := by
    rw [base_eq hx, inv_div]
    apply (eq_div_iff hxa.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hxa.ne']
    ring
  have hlog := Real.one_sub_inv_le_log_of_pos hb
  rw [he] at hlog
  exact sub_nonneg.mpr hlog

/-- Genuine mean-value monotonicity on the positive half-line. -/
theorem monotoneOn_logEuler {a : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (logEuler a) (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (hasDerivAt_logEuler ha hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_logEuler ha (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    exact deriv_logEuler_nonneg ha (interior_subset hx)

/-- Positive-index Euler powers; there is no artificial denominator or exponent zero case. -/
def eulerPower (a : ℝ) (n : ℕ) : ℝ :=
  (1 + a / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)

/-- The reciprocal Euler powers, without any identification with a resolvent multiplier. -/
def eulerInverse (a : ℝ) (n : ℕ) : ℝ := (eulerPower a n)⁻¹

private theorem exp_logEuler_nat {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.exp (logEuler a ((n + 1 : ℕ) : ℝ)) = eulerPower a n := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  change Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (1 + a / ((n + 1 : ℕ) : ℝ))) =
    (1 + a / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
  rw [Real.exp_nat_mul, Real.exp_log (base_pos ha hn)]

/-- Actual Euler-power monotonicity follows by exponentiating the proved logarithmic monotonicity. -/
theorem monotone_eulerPower {a : ℝ} (ha : 0 ≤ a) : Monotone (eulerPower a) := by
  intro m n hmn
  rw [← exp_logEuler_nat ha m, ← exp_logEuler_nat ha n]
  apply Real.exp_le_exp.mpr
  apply monotoneOn_logEuler ha
  · change 0 < ((m + 1 : ℕ) : ℝ)
    positivity
  · change 0 < ((n + 1 : ℕ) : ℝ)
    positivity
  · exact_mod_cast Nat.add_le_add_right hmn 1

/-- The genuine reciprocal Euler powers are antitone for every a>=0. -/
theorem antitone_eulerInverse {a : ℝ} (ha : 0 ≤ a) : Antitone (eulerInverse a) := by
  intro m n hmn
  have hm : 0 < eulerPower a m := by
    exact pow_pos (base_pos ha (by positivity : 0 < ((m + 1 : ℕ) : ℝ))) _
  have hn : 0 < eulerPower a n := by
    exact pow_pos (base_pos ha (by positivity : 0 < ((n + 1 : ℕ) : ℝ))) _
  exact (inv_le_inv₀ hn hm).mpr (monotone_eulerPower ha hmn)

end NumStability.Analysis.SpecialFunctions.EulerLogMonotonicity

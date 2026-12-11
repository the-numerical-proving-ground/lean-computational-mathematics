import ComputationalMathematics.Analysis.InnerProductSpace.DirichletResolventMultiplier
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatMultiplier
import ComputationalMathematics.Analysis.SpecialFunctions.EulerLogMonotonicity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Actual uniform Euler convergence on the closed unit spectral interval

The literal positive-step rational multipliers are raised to the genuinely
positive power n+1. Time zero is the identity approximation, matching the
existing actual heat multiplier at EVERY spectral value including zero.
At positive time the spectral zero remains zero. Genuine reciprocal-Euler
antitonicity, the pinned real exponential limit and actual continuity prove
uniform convergence on [0,1] by Dini. No convergence, functional-calculus,
resolvent identification or Markov profile is supplied as a premise.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.DirichletEulerUniformConvergence

open DirichletResolventMultiplier DirichletHeatMultiplier
open NumStability.Analysis.SpecialFunctions.EulerLogMonotonicity

/-- Literal Euler powers at positive time, and the genuine identity at time zero. -/
def eulerApproximation (t : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  if t = 0 then 1 else
    resolventMultiplier (t / ((n + 1 : ℕ) : ℝ)) r ^ (n + 1)

/-- The actual time-zero completion is the identity at all spectral values, including zero. -/
theorem eulerApproximation_zero_time (n : ℕ) (r : ℝ) : eulerApproximation 0 n r = 1 := by
  simp only [eulerApproximation, ite_true]

/-- Positive time retains the actual zero-spectral-value completion, with no 0^0 convention. -/
theorem eulerApproximation_zero_spectrum {t : ℝ} (ht : 0 < t) (n : ℕ) :
    eulerApproximation t n 0 = 0 := by
  rw [eulerApproximation, ite_eq_right ht.ne', resolventMultiplier_zero,
    zero_pow (Nat.succ_ne_zero n)]

private theorem exponent_nonneg {t r : ℝ} (ht : 0 ≤ t)
    (hr : r ∈ Icc (0 : ℝ) 1) (hrp : 0 < r) : 0 ≤ t * (r⁻¹ - 1) := by
  have hi : 1 ≤ r⁻¹ := by
    rw [← one_div r]
    apply (le_div_iff₀ hrp).mpr
    simpa only [one_mul] using hr.2
  exact mul_nonneg ht (sub_nonneg.mpr hi)

private theorem eulerApproximation_eq_inverse {t r : ℝ} (ht : 0 < t)
    (hr : r ∈ Icc (0 : ℝ) 1) (hrp : 0 < r) (n : ℕ) :
    eulerApproximation t n r = eulerInverse (t * (r⁻¹ - 1)) n := by
  let a := t * (r⁻¹ - 1)
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hh : 0 < t / m := div_pos ht hm
  have hd := denominator_pos hh hr
  have ha : 0 ≤ a := exponent_nonneg ht.le hr hrp
  have hb : 0 < 1 + a / m := by
    have hq := div_nonneg ha hm.le
    linarith
  have hq : resolventMultiplier (t / m) r = (1 + a / m)⁻¹ := by
    unfold resolventMultiplier
    dsimp only [a]
    field_simp [hm.ne', hrp.ne', hd.ne', hb.ne']
    ring
  rw [eulerApproximation, ite_eq_right ht.ne']
  change resolventMultiplier (t / m) r ^ (n + 1) =
    ((1 + a / m) ^ (n + 1))⁻¹
  rw [hq, inv_pow]

private theorem continuousOn_eulerApproximation {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ContinuousOn (eulerApproximation t n) (Icc (0 : ℝ) 1) := by
  by_cases ht0 : t = 0
  · have he : eulerApproximation t n = fun _ : ℝ => (1 : ℝ) := by
      funext r
      rw [ht0]
      exact eulerApproximation_zero_time n r
    rw [he]
    exact continuousOn_const
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hc := (continuousOn_resolventMultiplier (div_pos htp hn)).pow (n + 1)
    have he : eulerApproximation t n = fun r : ℝ =>
        resolventMultiplier (t / ((n + 1 : ℕ) : ℝ)) r ^ (n + 1) := by
      funext r
      unfold eulerApproximation
      rw [ite_eq_right ht0]
    rw [he]
    exact hc

/-- Actual antitonicity of the literal Euler approximations for each parameter in [0,1]. -/
theorem antitone_eulerApproximation {t r : ℝ} (ht : 0 ≤ t)
    (hr : r ∈ Icc (0 : ℝ) 1) : Antitone (fun n => eulerApproximation t n r) := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simpa only [eulerApproximation_zero_time] using
      (antitone_const : Antitone (fun _ : ℕ => (1 : ℝ)))
  · rcases eq_or_lt_of_le hr.1 with rfl | hrp
    · simpa only [eulerApproximation_zero_spectrum htp] using
        (antitone_const : Antitone (fun _ : ℕ => (0 : ℝ)))
    · intro m n hmn
      change eulerApproximation t n r ≤ eulerApproximation t m r
      rw [eulerApproximation_eq_inverse htp hr hrp m,
        eulerApproximation_eq_inverse htp hr hrp n]
      exact antitone_eulerInverse (exponent_nonneg htp.le hr hrp) hmn

/-- Genuine pointwise Euler convergence to the SAME actual heat multiplier, including both endpoints. -/
theorem tendsto_eulerApproximation {t r : ℝ} (ht : 0 ≤ t)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => eulerApproximation t n r) atTop (𝓝 (multiplier t r)) := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simpa only [eulerApproximation_zero_time, multiplier_zero_time] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · rcases eq_or_lt_of_le hr.1 with rfl | hrp
    · simpa only [eulerApproximation_zero_spectrum htp,
        multiplier_of_nonpos htp (show (0 : ℝ) ≤ 0 from le_rfl)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · let a := t * (r⁻¹ - 1)
      have hp : Tendsto (eulerPower a) atTop (𝓝 (Real.exp a)) := by
        simpa only [Function.comp_def, eulerPower] using!
          (Real.tendsto_one_add_div_pow_exp a).comp (tendsto_add_atTop_nat 1)
      have hi : Tendsto (eulerInverse a) atTop (𝓝 ((Real.exp a)⁻¹)) :=
        hp.inv₀ (Real.exp_pos a).ne'
      have he : (Real.exp a)⁻¹ = multiplier t r := by
        rw [← Real.exp_neg, multiplier_of_pos htp hrp]
        congr 1
        dsimp only [a]
        rw [div_eq_mul_inv]
        ring
      rw [he] at hi
      exact hi.congr' (Eventually.of_forall fun n =>
        (eulerApproximation_eq_inverse htp hr hrp n).symm)

/-- Actual compact Dini convergence: all convergence and monotonicity premises are proved here. -/
theorem tendstoUniformlyOn_eulerApproximation {t : ℝ} (ht : 0 ≤ t) :
    TendstoUniformlyOn (eulerApproximation t) (multiplier t) atTop (Icc (0 : ℝ) 1) := by
  exact Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n => continuousOn_eulerApproximation ht n)
    (fun r hr => antitone_eulerApproximation ht hr)
    (multiplier_continuous t).continuousOn
    (fun r hr => tendsto_eulerApproximation ht hr)

end NumStability.Analysis.InnerProductSpace.DirichletEulerUniformConvergence

import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEulerUniformConvergence
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat

/-!
# Operator-norm Euler convergence from the actual scalar uniform limit

On the existing complex Hilbert operator
algebra, the literal scalar Euler approximations define genuine continuous
functional-calculus values. Positivity and the actual operator-norm bound put
the spectrum in [0,1]. The proved scalar uniform limit and the CFC norm estimate
then give operator-norm convergence to the same actual heat operator. Positive
time identifies these approximants with powers of the literal rational CFC
step; time zero is the actual identity, including at spectral zero.

The ordinary positive-contraction hypotheses are explicit. No resolvent
identification, operator-limit, Markov or semigroup profile is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCEulerConvergence

open DirichletResolventMultiplier DirichletHeatMultiplier
open DirichletEulerUniformConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The actual CFC value of the literal scalar Euler approximation. -/
def eulerOperator (R : H →L[ℂ] H) (t : ℝ) (n : ℕ) : H →L[ℂ] H :=
  cfc (eulerApproximation t n) R

private theorem approximation_continuousOn {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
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

/-- Actual positivity and continuity identify the value with the genuine cfcHom. -/
theorem eulerOperator_eq_cfcHom (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    eulerOperator R t n = cfcHom (R := ℝ) hR.isSelfAdjoint
      ⟨fun r : spectrum ℝ R => eulerApproximation t n r,
        ((approximation_continuousOn ht n).mono
          (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn)).domRestrict⟩ := by
  exact cfc_apply (eulerApproximation t n) R hR.isSelfAdjoint
    ((approximation_continuousOn ht n).mono
      (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn))

omit [Nontrivial H] in
/-- The genuine zero-time operator is the identity, with no zero-step quotient convention. -/
theorem eulerOperator_zero (R : H →L[ℂ] H) (hR : R.IsPositive) (n : ℕ) :
    eulerOperator R 0 n = 1 := by
  have hf : eulerApproximation 0 n = fun _ : ℝ => (1 : ℝ) :=
    funext (eulerApproximation_zero_time n)
  change cfc (eulerApproximation 0 n) R = 1
  rw [hf]
  exact cfc_const_one ℝ R hR.isSelfAdjoint

/-- At positive time these are powers of the actual rational CFC step operator. -/
theorem eulerOperator_eq_step_power (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    eulerOperator R t n =
      (cfc (resolventMultiplier (t / ((n + 1 : ℕ) : ℝ))) R) ^ (n + 1) := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : ContinuousOn (resolventMultiplier (t / ((n + 1 : ℕ) : ℝ)))
      (spectrum ℝ R) :=
    (continuousOn_resolventMultiplier (div_pos ht hn)).mono
      (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn)
  have hf : eulerApproximation t n = fun r : ℝ =>
      resolventMultiplier (t / ((n + 1 : ℕ) : ℝ)) r ^ (n + 1) := by
    funext r
    unfold eulerApproximation
    rw [ite_eq_right ht.ne']
  change cfc (eulerApproximation t n) R = _
  rw [hf]
  exact cfc_pow _ (n + 1) R hc hR.isSelfAdjoint

/-- The CFC operator error is bounded by the actual scalar error on the spectral interval. -/
theorem norm_eulerOperator_sub_heat_le (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    {c : ℝ} (hc : 0 ≤ c)
    (herror : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖eulerApproximation t n r - multiplier t r‖ ≤ c) :
    ‖eulerOperator R t n - DirichletCFCHeat.heat R t‖ ≤ c := by
  have hca := (approximation_continuousOn ht n).mono
    (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn)
  change ‖cfc (eulerApproximation t n) R - cfc (multiplier t) R‖ ≤ c
  rw [← cfc_sub (eulerApproximation t n) (multiplier t) R hca
    (multiplier_continuous t).continuousOn]
  apply norm_cfc_le hc
  intro r hr
  exact herror r (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn hr)

/-- Genuine fixed-time convergence in the existing operator norm follows from scalar uniformity. -/
theorem tendsto_eulerOperator (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => eulerOperator R t n) atTop (𝓝 (DirichletCFCHeat.heat R t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hscalar := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_eulerApproximation ht)) (ε / 2) hhalf
  filter_upwards [hscalar] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt
    (norm_eulerOperator_sub_heat_le R hR hRn ht n hhalf.le ?_) (half_lt_self hε)
  intro r hr
  have he := (hn r hr).le
  simpa only [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using he

/-- The positive-time powers of the literal rational CFC steps converge in operator norm. -/
theorem tendsto_step_power (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      (cfc (resolventMultiplier (t / ((n + 1 : ℕ) : ℝ))) R) ^ (n + 1))
      atTop (𝓝 (DirichletCFCHeat.heat R t)) := by
  have he : (fun n => eulerOperator R t n) = (fun n : ℕ =>
      (cfc (resolventMultiplier (t / ((n + 1 : ℕ) : ℝ))) R) ^ (n + 1)) :=
    funext (eulerOperator_eq_step_power R hR hRn ht)
  rw [← he]
  exact tendsto_eulerOperator R hR hRn ht.le

end NumStability.Analysis.InnerProductSpace.DirichletCFCEulerConvergence

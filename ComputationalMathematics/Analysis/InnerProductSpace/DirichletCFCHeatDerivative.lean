import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatMultiplierDerivative
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Actual positive-time CFC derivatives on the resolvent range

The actual uniform weighted scalar remainder
is transferred through the CFC norm estimate, proving an operator derivative
of heat(R,t)*R. Actual CFC multiplication identifies its derivative with
(R-1)*heat(R,t). Evaluation gives a genuine time derivative on every actual
resolvent image vector. Ordinary positive-contraction inputs are explicit;
no derivative, generator, PDE, smoothing or Markov profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCHeatDerivative

open DirichletHeatMultiplier DirichletHeatMultiplierDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The SAME actual heat operator composed with the actual resolvent. -/
def weightedHeat (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  DirichletCFCHeat.heat R t * R

/-- Actual CFC applied to the literal nonsingular weighted scalar derivative. -/
def weightedHeatDerivative (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (weightedDerivative t) R

private theorem weighted_continuous (t : ℝ) :
    Continuous (fun r : ℝ => r * multiplier t r) :=
  continuous_id.mul (multiplier_continuous t)

private theorem derivative_continuous (t : ℝ) : Continuous (weightedDerivative t) :=
  (continuous_const.sub continuous_id).neg.mul (multiplier_continuous t)

omit [Nontrivial H] in
private theorem cfc_weighted (R : H →L[ℂ] H) (hR : R.IsPositive) (t : ℝ) :
    cfc (fun r : ℝ => r * multiplier t r) R = weightedHeat R t := by
  have hf : (fun r : ℝ => r * multiplier t r) =
      (fun r : ℝ => multiplier t r * r) := funext fun r => mul_comm _ _
  rw [hf, cfc_mul (multiplier t) (fun r : ℝ => r) R
    (multiplier_continuous t).continuousOn continuous_id.continuousOn,
    cfc_id' ℝ R hR.isSelfAdjoint]
  rfl

omit [Nontrivial H] in
/-- Actual CFC algebra identifies the derivative without supplying a generator equation. -/
theorem weightedHeatDerivative_eq (R : H →L[ℂ] H) (hR : R.IsPositive) (t : ℝ) :
    weightedHeatDerivative R t = (R - 1) * DirichletCFCHeat.heat R t := by
  have hf : weightedDerivative t = fun r : ℝ => (r - 1) * multiplier t r := by
    funext r
    unfold weightedDerivative
    ring
  change cfc (weightedDerivative t) R = _
  rw [hf, cfc_mul (fun r : ℝ => r - 1) (multiplier t) R
    (continuous_id.sub continuous_const).continuousOn (multiplier_continuous t).continuousOn,
    cfc_sub (fun r : ℝ => r) (fun _ : ℝ => 1) R
      continuous_id.continuousOn continuous_const.continuousOn,
    cfc_id' ℝ R hR.isSelfAdjoint, cfc_const_one ℝ R hR.isSelfAdjoint]
  rfl

/-- The actual operator first-order remainder obeys the literal scalar CFC estimate. -/
theorem norm_weightedHeat_remainder_le (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) (s t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hscalar : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖r * multiplier s r - r * multiplier t r - (s - t) * weightedDerivative t r‖ ≤ c) :
    ‖weightedHeat R s - weightedHeat R t - (s - t) • weightedHeatDerivative R t‖ ≤ c := by
  have hf : cfc (fun r : ℝ =>
      r * multiplier s r - r * multiplier t r - (s - t) * weightedDerivative t r) R =
      weightedHeat R s - weightedHeat R t - (s - t) • weightedHeatDerivative R t := by
    rw [cfc_sub (fun r : ℝ => r * multiplier s r - r * multiplier t r)
      (fun r : ℝ => (s - t) * weightedDerivative t r) R
      ((weighted_continuous s).sub (weighted_continuous t)).continuousOn
      (continuous_const.mul (derivative_continuous t)).continuousOn,
      cfc_sub (fun r : ℝ => r * multiplier s r) (fun r : ℝ => r * multiplier t r) R
        (weighted_continuous s).continuousOn (weighted_continuous t).continuousOn,
      cfc_const_mul (s - t) (weightedDerivative t) R (derivative_continuous t).continuousOn,
      cfc_weighted R hR s, cfc_weighted R hR t]
    rfl
  rw [← hf]
  apply norm_cfc_le hc
  intro r hr
  exact hscalar r (DirichletCFCHeat.spectrum_subset_unitInterval R hR hRn hr)

/-- The genuine uniform scalar remainder proves a time derivative in the SAME operator norm. -/
theorem hasDerivAt_weightedHeat (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightedHeat R) (weightedHeatDerivative R t) t := by
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [eventually_uniform_weighted_remainder ht hε] with s hs
  exact norm_weightedHeat_remainder_le R hR hRn s t
    (mul_nonneg hε.le (norm_nonneg _)) hs

/-- Every actual resolvent-image vector has the genuine positive-time heat derivative. -/
theorem hasDerivAt_heat_range (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 < t) (v : H) :
    HasDerivAt (fun s : ℝ => DirichletCFCHeat.heat R s (R v))
      (((R - 1) * DirichletCFCHeat.heat R t) v) t := by
  let evalLinear : (H →L[ℂ] H) →ₗ[ℝ] H :=
    { toFun := fun A => A v
      map_add' := fun A B => rfl
      map_smul' := fun c A => by rfl }
  let ev : (H →L[ℂ] H) →L[ℝ] H := evalLinear.mkContinuous ‖v‖ (by
    intro A
    change ‖A v‖ ≤ ‖v‖ * ‖A‖
    simpa only [mul_comm] using A.le_opNorm v)
  have hd := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_weightedHeat R hR hRn ht)
  change HasDerivAt (fun s : ℝ => DirichletCFCHeat.heat R s (R v))
    (weightedHeatDerivative R t v) t at hd
  rw [weightedHeatDerivative_eq R hR t] at hd
  exact hd

end NumStability.Analysis.InnerProductSpace.DirichletCFCHeatDerivative

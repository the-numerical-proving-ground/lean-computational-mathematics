import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeatDerivative
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeatPreimage
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Genuine positive-time derivatives on the full Hilbert space

At a fixed positive time t, the actual semigroup splits at a=t/2. The
positive-time range factorization gives a fixed bounded right factor Q_a,
so the proved operator-norm derivative of heat(s)*R differentiates the
actual full heat locally. Literal inverse-multiplier addition identifies
the derivative with heat(t)-Q_t. No derivative, range or smoothing profile
is a premise; all original complex Hilbert and real operator norms remain.
No evolved spatial regularity or geometric PDE is asserted.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCHeatRegularization

open DirichletHeatMultiplier DirichletHeatInversePowers
open DirichletCFCHeat DirichletCFCHeatPreimage DirichletCFCHeatDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Genuine scalar addition and CFC multiplication give the actual preimage law. -/
theorem preimageOperator_add (R : H →L[ℂ] H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    preimageOperator R (s + t) = heat R s * preimageOperator R t := by
  change cfc (inversePowerMultiplier 1 (s + t)) R =
    cfc (multiplier s) R * cfc (inversePowerMultiplier 1 t) R
  rw [← cfc_mul (multiplier s) (inversePowerMultiplier 1 t) R
    (multiplier_continuous s).continuousOn
    (contDiff_inversePowerMultiplier 1 ht).continuous.continuousOn]
  apply cfc_congr
  intro r hr
  simp only [inversePowerMultiplier, multiplier_add hs ht.le]
  ring

private theorem snapshot_factor (R : H →L[ℂ] H) (hR : R.IsPositive)
    {a u : ℝ} (ha : 0 < a) (hau : a < u) :
    heat R u = weightedHeat R (u - a) * preimageOperator R a := by
  rw [weightedHeat, mul_assoc,
    ← heat_eq_resolvent_mul_preimageOperator R hR ha,
    ← heat_add R (sub_nonneg.mpr hau.le) ha.le, sub_add_cancel]

variable [Nontrivial H]

/-- The actual full heat has a genuine operator-norm derivative at every positive time. -/
theorem hasDerivAt_heat (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heat R) (heat R t - preimageOperator R t) t := by
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  have hmid : t - a = a := by dsimp [a]; ring
  have haa : a + a = t := by dsimp [a]; ring
  let B : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).flip (preimageOperator R a)
  have hbase : HasDerivAt (weightedHeat R) (weightedHeatDerivative R a) (t - a) := by
    rw [hmid]
    exact hasDerivAt_weightedHeat R hR hRn ha
  have harg : HasDerivAt (fun u : ℝ => u - a) 1 t := (hasDerivAt_id t).sub_const a
  have hd : HasDerivAt (fun u : ℝ => weightedHeat R (u - a) * preimageOperator R a)
      (weightedHeatDerivative R a * preimageOperator R a) t := by
    change HasDerivAt (fun u : ℝ => B (weightedHeat R (u - a)))
      (B (weightedHeatDerivative R a)) t
    simpa only [Function.comp_def, one_smul] using
      (B.hasFDerivAt.comp_hasDerivAt (t - a) hbase).scomp t harg
  have hder : weightedHeatDerivative R a * preimageOperator R a =
      heat R t - preimageOperator R t := by
    rw [weightedHeatDerivative_eq R hR a, mul_assoc,
      ← preimageOperator_add R ha.le ha, haa, sub_mul, one_mul,
      ← heat_eq_resolvent_mul_preimageOperator R hR ht]
  rw [hder] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with u hu
  exact snapshot_factor R hR ha hu

/-- Every actual Hilbert input has the derived positive-time derivative, without a range premise. -/
theorem hasDerivAt_heat_apply (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (v : H) :
    HasDerivAt (fun s : ℝ => heat R s v) ((heat R t - preimageOperator R t) v) t := by
  let evalLinear : (H →L[ℂ] H) →ₗ[ℝ] H :=
    { toFun := fun A => A v
      map_add' := fun A B => rfl
      map_smul' := fun c A => rfl }
  let ev : (H →L[ℂ] H) →L[ℝ] H := evalLinear.mkContinuous ‖v‖ (by
    intro A
    change ‖A v‖ ≤ ‖v‖ * ‖A‖
    simpa only [mul_comm] using A.le_opNorm v)
  have hd := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_heat R hR hRn ht)
  change HasDerivAt (fun s : ℝ => heat R s v) ((heat R t - preimageOperator R t) v) t at hd
  exact hd

end NumStability.Analysis.InnerProductSpace.DirichletCFCHeatRegularization

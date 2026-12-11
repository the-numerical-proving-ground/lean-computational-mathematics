import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An actual distributional first-order Friedrichs commutator formula

The input w belongs to the ORIGINAL real
L2 space of actual Haar measure; no derivative or H1 premise on w is supplied.
The distribution derivative acts by minus integration against the actual
Frechet derivative of a genuine compact smooth test. The actual coefficient
and translated kernel produce that genuine test. Differentiation of the
actual convolution, the actual test product rule and derived integrability
prove the literal commutator formula. Genuine coefficient derivative bounds
and mean value give the pointwise positive-kernel estimate.

The final uniform L2 operator estimate, dilation-invariant kernel moment bound
and vanishing commutator approximation remain separate obligations. This
leaf asserts no Young inequality, weak elliptic regularity or energy lift.
All original Euclidean/Lp norms and finite dimensions including zero remain.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal Convolution

namespace NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual compact test for the distribution a times the directional derivative of w. -/
def kernelTest (a ρ : E → ℝ) (x y : E) : ℝ := a y * ρ (x - y)

/-- The literal two-term first-order commutator kernel. -/
def commutatorKernel (a ρ : E → ℝ) (v x y : E) : ℝ :=
  (a x - a y) * fderiv ℝ ρ (x - y) v + fderiv ℝ a y v * ρ (x - y)

/-- The positive scalar kernel that will enter the remaining genuine L1-L2 Young estimate. -/
def positiveKernel (ρ : E → ℝ) (v x y : E) : ℝ :=
  ‖x - y‖ * |fderiv ℝ ρ (x - y) v| + ‖v‖ * |ρ (x - y)|

/-- Actual translated kernel times actual smooth coefficient is genuinely smooth and compactly supported. -/
theorem kernelTest_regular (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ) (x : E) :
    ContDiff ℝ ∞ (kernelTest a ρ x) ∧ HasCompactSupport (kernelTest a ρ x) := by
  refine ⟨ha.mul (hρ.comp (contDiff_const.sub contDiff_id)), ?_⟩
  exact (hcomp.comp_homeomorph (Homeomorph.subLeft x)).mul_left

/-- Actual Frechet product and pullback derivatives give the sign in the distributional formula. -/
theorem kernelTest_fderiv_apply (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (v x y : E) :
    fderiv ℝ (kernelTest a ρ x) y v =
      fderiv ℝ a y v * ρ (x - y) - a y * fderiv ℝ ρ (x - y) v := by
  have hs : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    have hc : HasFDerivAt (fun _ : E => x) (0 : E →L[ℝ] E) y :=
      hasFDerivAt_const (𝕜 := ℝ) x y
    have hi : HasFDerivAt (fun z : E => z) (ContinuousLinearMap.id ℝ E) y :=
      hasFDerivAt_id (𝕜 := ℝ) y
    simpa only [zero_sub] using! hc.sub hi
  have hk := ((hρ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y hs
  have hd := ((ha.differentiable (by simp)) y).hasFDerivAt.mul hk
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hd.fderiv
  calc
    _ = a y * -(fderiv ℝ ρ (x - y) v) + ρ (x - y) * fderiv ℝ a y v := by
      simpa only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, _root_.neg_apply,
        ContinuousLinearMap.id_apply, map_neg, smul_eq_mul] using! he
    _ = _ := by ring

/-- The coefficient bound is derived by actual mean value, not assumed as a commutator estimate. -/
theorem commutatorKernel_abs_le (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A) (v x y : E) :
    |commutatorKernel a ρ v x y| ≤ A * positiveKernel ρ v x y := by
  have hLip : LipschitzWith ⟨A, hA⟩ a := by
    apply lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable (by simp))
    intro y
    change ‖fderiv ℝ a y‖ ≤ A
    exact hDa y
  have hdiff : |a x - a y| ≤ A * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm] using! hLip.dist_le_mul x y
  have hderiv : |fderiv ℝ a y v| ≤ A * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ a y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDa y) (norm_nonneg v))
  calc
    _ ≤ |(a x - a y) * fderiv ℝ ρ (x - y) v| +
        |fderiv ℝ a y v * ρ (x - y)| := abs_add_le _ _
    _ = |a x - a y| * |fderiv ℝ ρ (x - y) v| + |fderiv ℝ a y v| * |ρ (x - y)| := by
      rw [abs_mul, abs_mul]
    _ ≤ (A * ‖x - y‖) * |fderiv ℝ ρ (x - y) v| + (A * ‖v‖) * |ρ (x - y)| :=
      add_le_add (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hderiv (abs_nonneg _))
    _ = _ := by unfold positiveKernel; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Literal distributional directional derivative; its use below is always on genuine compact smooth tests. -/
def weakDirectional (w : Lp ℝ 2 μ) (v : E) (ψ : E → ℝ) : ℝ :=
  -(∫ y, w y * fderiv ℝ ψ y v ∂μ)

/-- Actual a partial Jw minus actual J(a partial w), with the latter evaluated through a compact smooth test. -/
def commutator (a ρ : E → ℝ) (w : Lp ℝ 2 μ) (v x : E) : ℝ :=
  a x * (∫ y, w y * fderiv ℝ ρ (x - y) v ∂μ) - weakDirectional μ w v (kernelTest a ρ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem partialKernel_continuous (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (v x : E) :
    Continuous (fun y => fderiv ℝ ρ (x - y) v) :=
  ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_const.sub continuous_id)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem partialKernel_compact (ρ : E → ℝ) (hcomp : HasCompactSupport ρ) (v x : E) :
    HasCompactSupport (fun y => fderiv ℝ ρ (x - y) v) :=
  (hcomp.fderiv_apply ℝ v).comp_homeomorph (Homeomorph.subLeft x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficient_continuous (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (v x : E) : Continuous (commutatorKernel a ρ v x) :=
  ((continuous_const.sub ha.continuous).mul (partialKernel_continuous ρ hρ v x)).add
    (((ha.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hρ.continuous.comp (continuous_const.sub continuous_id)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficient_compact (a ρ : E → ℝ) (hcomp : HasCompactSupport ρ) (v x : E) :
    HasCompactSupport (commutatorKernel a ρ v x) :=
  (partialKernel_compact ρ hcomp v x).mul_left.add
    (hcomp.comp_homeomorph (Homeomorph.subLeft x)).mul_left

/-- Genuine compact-kernel convolution differentiation holds for actual L2 input, without a derivative premise on that input. -/
theorem mollified_fderiv_apply (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hcomp : HasCompactSupport ρ) (w : Lp ℝ 2 μ) (x v : E) :
    fderiv ℝ (fun z => ∫ y, w y * ρ (z - y) ∂μ) x v =
      ∫ y, w y * fderiv ℝ ρ (x - y) v ∂μ := by
  have hw : LocallyIntegrable w μ := (Lp.memLp w).locallyIntegrable (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hd := hcomp.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hw hρ1 x
  change fderiv ℝ (w ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] ρ) x v = _
  rw [hd.fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hw (hcomp.fderiv ℝ)
    (hρ.continuous_fderiv (by simp)) x v]
  rfl

/-- All three integrands in the actual distributional commutator formula are genuinely integrable. -/
theorem commutator_integrands_integrable (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ) (w : Lp ℝ 2 μ) (v x : E) :
    Integrable (fun y => w y * fderiv ℝ ρ (x - y) v) μ ∧
    Integrable (fun y => w y * fderiv ℝ (kernelTest a ρ x) y v) μ ∧
    Integrable (fun y => w y * commutatorKernel a ρ v x y) μ := by
  have hw : LocallyIntegrable w μ := (Lp.memLp w).locallyIntegrable (by norm_num)
  have ht := kernelTest_regular a ρ ha hρ hcomp x
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_eq_mul, mul_comm] using hw.integrable_smul_left_of_hasCompactSupport
      (partialKernel_continuous ρ hρ v x) (partialKernel_compact ρ hcomp v x)
  · simpa only [smul_eq_mul, mul_comm] using hw.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const) (ht.2.fderiv_apply ℝ v)
  · simpa only [smul_eq_mul, mul_comm] using hw.integrable_smul_left_of_hasCompactSupport
      (coefficient_continuous a ρ ha hρ v x) (coefficient_compact a ρ hcomp v x)

/-- The actual distribution test product rule yields the literal two-term Friedrichs commutator formula for every actual L2 input. -/
theorem commutator_integral_formula (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ) (w : Lp ℝ 2 μ) (v x : E) :
    commutator μ a ρ w v x = ∫ y, w y * commutatorKernel a ρ v x y ∂μ := by
  obtain ⟨hI, hT, _⟩ := commutator_integrands_integrable μ a ρ ha hρ hcomp w v x
  unfold commutator weakDirectional
  rw [sub_neg_eq_add, ← integral_const_mul, ← integral_add (hI.const_mul (a x)) hT]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [kernelTest_fderiv_apply a ρ ha hρ v x y]
  unfold commutatorKernel
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem positiveKernel_continuous (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (v x : E) :
    Continuous (positiveKernel ρ v x) :=
  ((continuous_const.sub continuous_id).norm.mul (partialKernel_continuous ρ hρ v x).abs).add
    (continuous_const.mul (hρ.continuous.comp (continuous_const.sub continuous_id)).abs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem positiveKernel_compact (ρ : E → ℝ) (hcomp : HasCompactSupport ρ) (v x : E) :
    HasCompactSupport (positiveKernel ρ v x) := by
  have hd := (partialKernel_compact ρ hcomp v x).norm
  have hr := (hcomp.comp_homeomorph (Homeomorph.subLeft x)).norm
  change HasCompactSupport (fun y => ‖x - y‖ * ‖fderiv ℝ ρ (x - y) v‖ + ‖v‖ * ‖ρ (x - y)‖)
  exact hd.mul_left.add hr.mul_left

/-- The actual pointwise positive-kernel control and its integrability are proved; no L2 Young bound is assumed. -/
theorem commutator_abs_le (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A)
    (w : Lp ℝ 2 μ) (v x : E) :
    Integrable (fun y => |w y| * positiveKernel ρ v x y) μ ∧
    |commutator μ a ρ w v x| ≤ A * ∫ y, |w y| * positiveKernel ρ v x y ∂μ := by
  have hwn : LocallyIntegrable (fun y => ‖w y‖) μ :=
    (Lp.memLp w).norm.locallyIntegrable (by norm_num)
  have hP : Integrable (fun y => |w y| * positiveKernel ρ v x y) μ := by
    simpa only [smul_eq_mul, Real.norm_eq_abs, mul_comm] using
      hwn.integrable_smul_left_of_hasCompactSupport
        (positiveKernel_continuous ρ hρ v x) (positiveKernel_compact ρ hcomp v x)
  have hI := (commutator_integrands_integrable μ a ρ ha hρ hcomp w v x).2.2
  refine ⟨hP, ?_⟩
  rw [commutator_integral_formula μ a ρ ha hρ hcomp w v x]
  calc
    _ ≤ ∫ y, |w y * commutatorKernel a ρ v x y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, A * (|w y| * positiveKernel ρ v x y) ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hI.norm) (hP.const_mul A)
      intro y
      change |w y * commutatorKernel a ρ v x y| ≤ A * (|w y| * positiveKernel ρ v x y)
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left (commutatorKernel_abs_le a ρ ha A hA hDa v x y) (abs_nonneg (w y))
      simpa only [mul_left_comm] using h
    _ = _ := integral_const_mul A _

end NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutator

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsCommutatorL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Actual positive kernel dilation and invariant Friedrichs control mass

The literal normalized kernel dilation
is globally smooth with compact support. Its actual Frechet derivative is
computed using the original scalar action and actual chain rule. Positive
scalar norm scaling gives the exact control-kernel dilation identity, and
actual Haar change of variables gives its invariant L1 moment, including
finite dimension zero. The genuine fixed-kernel L2 bound therefore has a
constant independent of the positive dilation scale.

No derivative-scaling, dilation-moment or commutator-bound profile is supplied.
The original E, Lp and Haar norms are retained. This boundedness is not the
vanishing commutator limit, a weak H1 lift or an elliptic/graph-core theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal

namespace NumStability.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation

open NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutator
open NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutatorL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal normalized positive dilation on the original model space. -/
def scaledKernel (ρ : E → ℝ) (δ : ℝ) (z : E) : ℝ :=
  (δ ^ Module.finrank ℝ E)⁻¹ * ρ (δ⁻¹ • z)

/-- Actual global smoothness follows from the original scalar linear map and multiplication. -/
theorem scaledKernel_contDiff (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (δ : ℝ) :
    ContDiff ℝ ∞ (scaledKernel ρ δ) :=
  contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))

/-- Genuine invertibility of positive dilation transports the actual compact support. -/
theorem scaledKernel_hasCompactSupport (ρ : E → ℝ) (hcomp : HasCompactSupport ρ)
    {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (scaledKernel ρ δ) := by
  have hi : IsUnit (δ⁻¹) := isUnit_iff_ne_zero.mpr (inv_ne_zero hδ.ne')
  have hc : HasCompactSupport (fun z : E => ρ (δ⁻¹ • z)) :=
    hcomp.comp_homeomorph (Homeomorph.smul hi.unit)
  exact hc.mul_left

/-- The actual Frechet derivative has exactly the normalization and inverse-scale factors. -/
theorem scaledKernel_fderiv_apply (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (δ : ℝ) (v z : E) :
    fderiv ℝ (scaledKernel ρ δ) z v =
      (δ ^ Module.finrank ℝ E)⁻¹ * (δ⁻¹ * fderiv ℝ ρ (δ⁻¹ • z) v) := by
  have hS : HasFDerivAt (fun y : E => δ⁻¹ • y)
      (δ⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_smul δ⁻¹
  have hD := (((hρ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hS).const_smul
    ((δ ^ Module.finrank ℝ E)⁻¹)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hD.fderiv
  simpa only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] using! he

/-- Actual original-norm scaling gives the literal control-kernel dilation formula. -/
theorem controlKernel_scaled (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    {δ : ℝ} (hδ : 0 < δ) (v z : E) :
    controlKernel (scaledKernel ρ δ) v z =
      (δ ^ Module.finrank ℝ E)⁻¹ * controlKernel ρ v (δ⁻¹ • z) := by
  have hc : 0 < (δ ^ Module.finrank ℝ E)⁻¹ := inv_pos.mpr (pow_pos hδ _)
  have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
  unfold controlKernel
  rw [scaledKernel_fderiv_apply ρ hρ δ v z]
  change ‖z‖ * |(δ ^ Module.finrank ℝ E)⁻¹ * (δ⁻¹ * fderiv ℝ ρ (δ⁻¹ • z) v)| +
      ‖v‖ * |(δ ^ Module.finrank ℝ E)⁻¹ * ρ (δ⁻¹ • z)| =
    (δ ^ Module.finrank ℝ E)⁻¹ *
      (‖δ⁻¹ • z‖ * |fderiv ℝ ρ (δ⁻¹ • z) v| + ‖v‖ * |ρ (δ⁻¹ • z)|)
  simp only [abs_mul, abs_of_pos hc, abs_of_pos hi, norm_smul, Real.norm_eq_abs]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual Haar change of variables proves exact invariant control mass, retaining dimension zero. -/
theorem integral_controlKernel_scaled (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    {δ : ℝ} (hδ : 0 < δ) (v : E) :
    (∫ z, controlKernel (scaledKernel ρ δ) v z ∂μ) = ∫ z, controlKernel ρ v z ∂μ := by
  calc
    _ = ∫ z, (δ ^ Module.finrank ℝ E)⁻¹ * controlKernel ρ v (δ⁻¹ • z) ∂μ :=
      integral_congr_ae (Eventually.of_forall (controlKernel_scaled ρ hρ hδ v))
    _ = (δ ^ Module.finrank ℝ E)⁻¹ * (∫ z, controlKernel ρ v (δ⁻¹ • z) ∂μ) :=
      integral_const_mul _ _
    _ = (δ ^ Module.finrank ℝ E)⁻¹ *
        (δ ^ Module.finrank ℝ E * ∫ z, controlKernel ρ v z ∂μ) := by
      congr 1
      simpa only [smul_eq_mul] using
        (Measure.integral_comp_inv_smul_of_nonneg μ (controlKernel ρ v) hδ.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), one_mul]

/-- The actual L2 bound is independent of every positive scale, without any H1 premise on the input. -/
theorem commutator_scaled_norm_le (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A)
    (w : Lp ℝ 2 μ) {δ : ℝ} (hδ : 0 < δ) (v : E) :
    ‖(commutator_memLp μ a (scaledKernel ρ δ) ha (scaledKernel_contDiff ρ hρ δ)
      (scaledKernel_hasCompactSupport ρ hcomp hδ) A hA hDa w v).toLp
      (commutator μ a (scaledKernel ρ δ) w v)‖ ≤
        A * (∫ z, controlKernel ρ v z ∂μ) * ‖w‖ := by
  have h := commutator_norm_le μ a (scaledKernel ρ δ) ha (scaledKernel_contDiff ρ hρ δ)
    (scaledKernel_hasCompactSupport ρ hcomp hδ) A hA hDa w v
  rwa [integral_controlKernel_scaled μ ρ hρ hδ v] at h

end NumStability.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation

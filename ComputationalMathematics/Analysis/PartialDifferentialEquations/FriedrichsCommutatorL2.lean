import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsCommutator
import ComputationalMathematics.MeasureTheory.Function.HaarYoungL1L2
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# L2 Friedrichs commutator bounds for compact smooth kernels

The actual commutator kernel gives joint measurability and a nonnegative
integrable control kernel. Haar convolution symmetry identifies its positive
majorant with Young convolution of the absolute-value L2 input. A uniform
first-derivative bound for the smooth coefficient then gives L2 membership
and the corresponding norm estimate for the commutator.

The results use the original Haar, model and L2 norms in every finite
dimension. The control-kernel mass remains explicit in the fixed-kernel bound.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal Convolution

namespace NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutatorL2

open NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutator
open NumStability.MeasureTheory.Function.HaarYoungL1L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal scale-dependent positive control kernel; its actual L1 mass is not assumed. -/
def controlKernel (ρ : E → ℝ) (v z : E) : ℝ :=
  ‖z‖ * |fderiv ℝ ρ z v| + ‖v‖ * |ρ z|

private theorem controlKernel_nonneg (ρ : E → ℝ) (v z : E) : 0 ≤ controlKernel ρ v z :=
  add_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (mul_nonneg (norm_nonneg _) (abs_nonneg _))

private theorem controlKernel_continuous (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (v : E) :
    Continuous (controlKernel ρ v) :=
  (continuous_norm.mul ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).abs).add
    (continuous_const.mul hρ.continuous.abs)

private theorem controlKernel_compact (ρ : E → ℝ) (hcomp : HasCompactSupport ρ) (v : E) :
    HasCompactSupport (controlKernel ρ v) := by
  change HasCompactSupport (fun z => ‖z‖ * ‖fderiv ℝ ρ z v‖ + ‖v‖ * ‖ρ z‖)
  exact (hcomp.fderiv_apply ℝ v).norm.mul_left.add hcomp.norm.mul_left

private theorem jointKernel_continuous (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (v : E) :
    Continuous (fun p : E × E => commutatorKernel a ρ v p.1 p.2) := by
  have hDρ : Continuous (fun z => fderiv ℝ ρ z v) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDa : Continuous (fun z => fderiv ℝ a z v) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (((ha.continuous.comp continuous_fst).sub (ha.continuous.comp continuous_snd)).mul
    (hDρ.comp (continuous_fst.sub continuous_snd))).add
      ((hDa.comp continuous_snd).mul (hρ.continuous.comp (continuous_fst.sub continuous_snd)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ E] in
/-- The genuine compact derivative kernel has derived finite nonnegative-control mass. -/
theorem controlKernel_integrable (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hcomp : HasCompactSupport ρ) (v : E) : Integrable (controlKernel ρ v) μ :=
  (controlKernel_continuous ρ hρ v).integrable_of_hasCompactSupport (controlKernel_compact ρ hcomp v)

/-- Actual joint kernel continuity, original L2 measurability and genuine integral measurability prove this property of the literal commutator. -/
theorem commutator_aestronglyMeasurable (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ) (w : Lp ℝ 2 μ) (v : E) :
    AEStronglyMeasurable (commutator μ a ρ w v) μ := by
  have hj : AEStronglyMeasurable
      (fun p : E × E => w p.2 * commutatorKernel a ρ v p.1 p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable w).comp_snd.mul (jointKernel_continuous a ρ ha hρ v).aestronglyMeasurable
  have he : commutator μ a ρ w v = fun x => ∫ y, w y * commutatorKernel a ρ v x y ∂μ :=
    funext fun x => commutator_integral_formula μ a ρ ha hρ hcomp w v x
  rw [he]
  exact hj.integral_prod_right'

private def absoluteInput (w : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp w).norm.toLp (fun y => ‖w y‖)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem absoluteInput_readout (w : Lp ℝ 2 μ) :
    (absoluteInput μ w : E → ℝ) =ᵐ[μ] fun y => |w y| := by
  simpa only [Real.norm_eq_abs] using! (Lp.memLp w).norm.coeFn_toLp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem absoluteInput_norm_le (w : Lp ℝ 2 μ) : ‖absoluteInput μ w‖ ≤ ‖w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [absoluteInput_readout μ w] with y hy
  rw [hy]
  simp only [Real.norm_eq_abs, abs_abs, le_refl]

private theorem positive_majorant_eq_young (ρ : E → ℝ) (w : Lp ℝ 2 μ) (v x : E) :
    (∫ y, |w y| * positiveKernel ρ v x y ∂μ) =
      youngConvolution μ (controlKernel ρ v) (absoluteInput μ w) x := by
  symm
  change ((controlKernel ρ v) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] (absoluteInput μ w)) x = _
  rw [convolution_mul_swap]
  apply integral_congr_ae
  filter_upwards [absoluteInput_readout μ w] with y hy
  rw [hy]
  change controlKernel ρ v (x - y) * |w y| = |w y| * controlKernel ρ v (x - y)
  exact mul_comm _ _

private theorem pointwise_young_bound (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A)
    (w : Lp ℝ 2 μ) (v x : E) :
    |commutator μ a ρ w v x| ≤
      A * youngConvolution μ (controlKernel ρ v) (absoluteInput μ w) x := by
  have hp := (commutator_abs_le μ a ρ ha hρ hcomp A hA hDa w v x).2
  rw [positive_majorant_eq_young μ ρ w v x] at hp
  exact hp

/-- Actual Young and derived positive-kernel control prove genuine L2 membership, without an H1 premise on w. -/
theorem commutator_memLp (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A)
    (w : Lp ℝ 2 μ) (v : E) : MemLp (commutator μ a ρ w v) 2 μ := by
  have hY := young_convolution_memLp μ (controlKernel ρ v) (controlKernel_integrable μ ρ hρ hcomp v)
    (controlKernel_nonneg ρ v) (absoluteInput μ w)
  apply (hY.const_mul A).mono' (commutator_aestronglyMeasurable μ a ρ ha hρ hcomp w v)
  filter_upwards [] with x
  change |commutator μ a ρ w v x| ≤
    A * youngConvolution μ (controlKernel ρ v) (absoluteInput μ w) x
  exact pointwise_young_bound μ a ρ ha hρ hcomp A hA hDa w v x

/-- The actual fixed-kernel L2 commutator bound has the derived kernel moment and coefficient derivative bound as its only constants. -/
theorem commutator_norm_le (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcomp : HasCompactSupport ρ)
    (A : ℝ) (hA : 0 ≤ A) (hDa : ∀ y, ‖fderiv ℝ a y‖ ≤ A)
    (w : Lp ℝ 2 μ) (v : E) :
    ‖(commutator_memLp μ a ρ ha hρ hcomp A hA hDa w v).toLp (commutator μ a ρ w v)‖ ≤
      A * (∫ z, controlKernel ρ v z ∂μ) * ‖w‖ := by
  have hC := commutator_memLp μ a ρ ha hρ hcomp A hA hDa w v
  have hK := controlKernel_integrable μ ρ hρ hcomp v
  have hY := young_convolution_memLp μ (controlKernel ρ v) hK (controlKernel_nonneg ρ v) (absoluteInput μ w)
  have hn : ‖hC.toLp (commutator μ a ρ w v)‖ ≤
      A * ‖hY.toLp (youngConvolution μ (controlKernel ρ v) (absoluteInput μ w))‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hC.coeFn_toLp, hY.coeFn_toLp] with x hc hy
    rw [hc, hy]
    change |commutator μ a ρ w v x| ≤
      A * |youngConvolution μ (controlKernel ρ v) (absoluteInput μ w) x|
    exact (pointwise_young_bound μ a ρ ha hρ hcomp A hA hDa w v x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hA)
  have hYN := young_convolution_norm_le μ (controlKernel ρ v) hK (controlKernel_nonneg ρ v) (absoluteInput μ w)
  have hmass : 0 ≤ ∫ z, controlKernel ρ v z ∂μ := integral_nonneg (controlKernel_nonneg ρ v)
  calc
    _ ≤ A * ‖hY.toLp (youngConvolution μ (controlKernel ρ v) (absoluteInput μ w))‖ := hn
    _ ≤ A * ((∫ z, controlKernel ρ v z ∂μ) * ‖absoluteInput μ w‖) :=
      mul_le_mul_of_nonneg_left hYN hA
    _ ≤ A * ((∫ z, controlKernel ρ v z ∂μ) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (absoluteInput_norm_le μ w) hmass) hA
    _ = _ := by ring

end NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutatorL2

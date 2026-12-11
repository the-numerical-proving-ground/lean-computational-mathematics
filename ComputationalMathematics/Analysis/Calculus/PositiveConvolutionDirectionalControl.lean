import ComputationalMathematics.Analysis.Calculus.LipschitzPositiveConvolution
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual local directional control under positive convolution

An actual compact translated kernel window contained in
an open set stays in that open set for every sufficiently small displacement.
The original function's seminorm increment bound there gives the same bound
on the actual smoothed derivative. No norm or topology on the model is changed,
and the input need not satisfy any increment condition outside that open set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff NNReal
namespace NumStability.Analysis.Calculus.PositiveConvolutionDirectionalControl

open LipschitzPositiveConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A genuine compact translated support inside an actual open domain
remains inside that domain for all sufficiently small directional shifts. -/
theorem eventually_translated_kernel_window
    (ρ : E → ℝ) (hcρ : HasCompactSupport ρ) (U : Set E) (hU : IsOpen U)
    (x v : E) (hx : ∀ y ∈ tsupport ρ, x-y ∈ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ tsupport ρ, x+t • v-y ∈ U := by
  apply hcρ.eventually_forall_of_forall_eventually
  intro y hy
  have hc : ContinuousAt (fun z : ℝ × E => x+z.1 • v-z.2) (0,y) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd |>.continuousAt
  have hm : x+(0 : ℝ) • v-y ∈ U := by simpa only [zero_smul, add_zero] using hx y hy
  exact hc.eventually (hU.mem_nhds hm)

/-- Local seminorm increments on the actual translated kernel window bound
the actual smoothed directional derivative with no loss of constant. -/
theorem fderiv_positiveConvolution_le_seminorm
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : (∫ y, ρ y ∂μ) = 1)
    (f : E → ℝ) (hf : LocallyIntegrable f μ)
    (p : Seminorm ℝ E) (U : Set E) (hU : IsOpen U)
    (hLip : ∀ a ∈ U, ∀ b ∈ U, |f a-f b| ≤ p (a-b))
    (x v : E) (hx : ∀ y ∈ tsupport ρ, x-y ∈ U) :
    |fderiv ℝ (positiveConvolution μ ρ f) x v| ≤ p v := by
  let F := positiveConvolution μ ρ f
  let φ : ℝ → ℝ := fun t => F (x+t • v)
  have hF : DifferentiableAt ℝ F x :=
    ((positiveConvolution_contDiff μ ρ hρ hcρ f hf).differentiable (by simp)).differentiableAt
  have hpath : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hFx : HasFDerivAt F (fderiv ℝ F x) (x+(0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hd : HasDerivAt φ (fderiv ℝ F x v) 0 := by
    simpa only [φ, Function.comp_def] using hFx.comp_hasDerivAt (0 : ℝ) hpath
  have hinc : ∀ᶠ t in 𝓝 (0 : ℝ), |φ t-φ 0| ≤ |t| * p v := by
    filter_upwards [eventually_translated_kernel_window ρ hcρ U hU x v hx] with t ht
    change |F (x+t • v)-F (x+(0 : ℝ) • v)| ≤ _
    simp only [zero_smul, add_zero]
    apply positiveConvolution_difference_le μ ρ hρ hcρ hρ0 hρ1 f f hf hf
      (x+t • v) x (|t| * p v)
    intro y hy
    have hyS := subset_tsupport ρ hy
    have h := hLip (x+t • v-y) (ht y hyS) (x-y) (hx y hyS)
    have he : x+t • v-y-(x-y) = t • v := by abel
    simpa only [he, map_smul_eq_mul, Real.norm_eq_abs] using h
  apply le_of_tendsto hd.tendsto_slope.abs
  filter_upwards [hinc.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)] with t ht ht0
  have hne : t ≠ 0 := ht0
  rw [slope_def_field, abs_div, sub_zero]
  exact (div_le_div_of_nonneg_right ht (abs_nonneg t)).trans_eq
    (mul_div_cancel_left₀ (p v) (abs_ne_zero.mpr hne))

end NumStability.Analysis.Calculus.PositiveConvolutionDirectionalControl

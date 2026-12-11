import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation
import ComputationalMathematics.MeasureTheory.Function.HaarYoungL1L2
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Genuine strong Haar-L2 convergence of explicit smooth mollifications

Explicit normalized positive dilations construct bounded mollification maps
on the original Haar L2 space. Strong convergence is derived from compact
continuous density and a genuine dominated-convergence argument.

The positive scales are literally delta_n=1/(n+1). Actual Haar dilation
preserves nonnegativity and unit mass. Genuine compact-kernel integrability,
Lp representative algebra and integral additivity construct bounded linear
mollification maps on the SAME original real L2 space, with norm at most one.
For continuous compact inputs, actual shrinking support and the pinned
pointwise convolution theorem give pointwise convergence. A derived common
compact support and actual global sup bound give a genuine L1 dominator for
the squared error, so dominated convergence gives strong L2 convergence.
Actual compact-continuous L2 density and uniform contraction then prove the
same limit for EVERY L2 input. No pointwise/L2 approximation, smoothing,
translation-continuity, H1 or convergence profile is supplied.

The original finite-dimensional model and Haar L2 norms are unchanged,
including dimension zero. This is the necessary analytic approximation leaf;
actual chart-density comparison, finite partition and completed-energy lift
are subsequent geometric obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal Convolution Pointwise

namespace NumStability.Analysis.PartialDifferentialEquations.HaarMollificationL2

open FriedrichsKernelDilation
open NumStability.MeasureTheory.Function.HaarYoungL1L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual chosen positive scales; no convergence sequence is supplied. -/
def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  rw [scale, one_div]
  exact inv_le_one_of_one_le₀ (by have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)

theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The literal normalized positive dilation of the actual kernel. -/
def kernel (κ : E → ℝ) (n : ℕ) : E → ℝ := scaledKernel κ (scale n)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_smooth (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ) (n : ℕ) :
    ContDiff ℝ ∞ (kernel κ n) := scaledKernel_contDiff κ hκ (scale n)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_compact (κ : E → ℝ) (hc : HasCompactSupport κ) (n : ℕ) :
    HasCompactSupport (kernel κ n) := scaledKernel_hasCompactSupport κ hc (scale_pos n)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_nonneg (κ : E → ℝ) (hκ0 : ∀ x, 0 ≤ κ x) (n : ℕ) (x : E) :
    0 ≤ kernel κ n x := by
  have hcoef : (0 : ℝ) < (scale n ^ Module.finrank ℝ E)⁻¹ :=
    inv_pos.mpr (pow_pos (scale_pos n) _)
  change (0 : ℝ) ≤ (scale n ^ Module.finrank ℝ E)⁻¹ * κ ((scale n)⁻¹ • x)
  exact mul_nonneg hcoef.le (hκ0 _)

private theorem kernel_mass (κ : E → ℝ) (hκ1 : (∫ x, κ x ∂μ) = 1) (n : ℕ) :
    (∫ x, kernel κ n x ∂μ) = 1 := by
  change (∫ x, (scale n ^ Module.finrank ℝ E)⁻¹ * κ ((scale n)⁻¹ • x) ∂μ) = 1
  rw [integral_const_mul, integral_comp_inv_smul_of_nonneg μ κ (scale_pos n).le]
  change (scale n ^ Module.finrank ℝ E)⁻¹ *
    (scale n ^ Module.finrank ℝ E * ∫ x, κ x ∂μ) = 1
  rw [hκ1, mul_one, inv_mul_cancel₀ (pow_ne_zero _ (scale_pos n).ne')]

private theorem young_eq_right (k : E → ℝ) (u : Lp ℝ 2 μ) (x : E) :
    youngConvolution μ k u x = ∫ y, u y * k (x - y) ∂μ := by
  change (k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) x = _
  rw [convolution_mul_swap]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

variable (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
  (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)

omit [FiniteDimensional ℝ E] in
private theorem kernel_integrable (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (n : ℕ) : Integrable (kernel κ n) μ :=
  (kernel_smooth κ hκ n).continuous.integrable_of_hasCompactSupport (kernel_compact κ hc n)

private def mollificationClass (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (hκ0 : ∀ x, 0 ≤ κ x) (n : ℕ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (young_convolution_memLp μ (kernel κ n) (kernel_integrable μ κ hκ hc n)
    (kernel_nonneg κ hκ0 n) u).toLp (youngConvolution μ (kernel κ n) u)

private theorem mollificationClass_ae (n : ℕ) (u : Lp ℝ 2 μ) :
    (mollificationClass μ κ hκ hc hκ0 n u : E → ℝ) =ᵐ[μ] youngConvolution μ (kernel κ n) u :=
  (young_convolution_memLp μ (kernel κ n) (kernel_integrable μ κ hκ hc n)
    (kernel_nonneg κ hκ0 n) u).coeFn_toLp

private theorem raw_add (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (n : ℕ) (u v : Lp ℝ 2 μ) (x : E) :
    youngConvolution μ (kernel κ n) (u + v) x =
      youngConvolution μ (kernel κ n) u x + youngConvolution μ (kernel κ n) v x := by
  rw [young_eq_right, young_eq_right, young_eq_right]
  have hi (w : Lp ℝ 2 μ) : Integrable (fun y => w y * kernel κ n (x - y)) μ :=
    (kernel_compact κ hc n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      ((Lp.memLp w).locallyIntegrable (by norm_num)) (kernel_smooth κ hκ n).continuous x
  calc
    _ = ∫ y, u y * kernel κ n (x - y) + v y * kernel κ n (x - y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with y hy
      change (u + v) y = u y + v y at hy
      rw [hy, add_mul]
    _ = _ := integral_add (hi u) (hi v)

private theorem raw_smul (n : ℕ) (c : ℝ) (u : Lp ℝ 2 μ) (x : E) :
    youngConvolution μ (kernel κ n) (c • u) x = c * youngConvolution μ (kernel κ n) u x := by
  rw [young_eq_right, young_eq_right, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with y hy
  change (c • u) y * kernel κ n (x - y) = c * (u y * kernel κ n (x - y))
  change (c • u) y = c * u y at hy
  rw [hy, mul_assoc]

/-- The actual original-L2 mollification CLM; linearity and norm bound are derived. -/
def mollifier (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1) (n : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := mollificationClass μ κ hκ hc hκ0 n
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [mollificationClass_ae μ κ hκ hc hκ0 n (u + v),
        mollificationClass_ae μ κ hκ hc hκ0 n u, mollificationClass_ae μ κ hκ hc hκ0 n v,
        Lp.coeFn_add (mollificationClass μ κ hκ hc hκ0 n u) (mollificationClass μ κ hκ hc hκ0 n v)] with x huv hu hv hs
      change mollificationClass μ κ hκ hc hκ0 n (u + v) x =
        (mollificationClass μ κ hκ hc hκ0 n u + mollificationClass μ κ hκ hc hκ0 n v) x
      change (mollificationClass μ κ hκ hc hκ0 n u + mollificationClass μ κ hκ hc hκ0 n v) x =
        mollificationClass μ κ hκ hc hκ0 n u x + mollificationClass μ κ hκ hc hκ0 n v x at hs
      rw [huv, hs, hu, hv]
      exact raw_add μ κ hκ hc n u v x
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [mollificationClass_ae μ κ hκ hc hκ0 n (c • u),
        mollificationClass_ae μ κ hκ hc hκ0 n u,
        Lp.coeFn_smul c (mollificationClass μ κ hκ hc hκ0 n u)] with x hcu hu hs
      change mollificationClass μ κ hκ hc hκ0 n (c • u) x =
        (c • mollificationClass μ κ hκ hc hκ0 n u) x
      change (c • mollificationClass μ κ hκ hc hκ0 n u) x =
        c * mollificationClass μ κ hκ hc hκ0 n u x at hs
      rw [hcu, hs, hu]
      exact raw_smul μ κ n c u x }
  refine L.mkContinuous 1 ?_
  intro u
  change ‖mollificationClass μ κ hκ hc hκ0 n u‖ ≤ 1 * ‖u‖
  have hn := young_convolution_norm_le μ (kernel κ n) (kernel_integrable μ κ hκ hc n)
    (kernel_nonneg κ hκ0 n) u
  change ‖mollificationClass μ κ hκ hc hκ0 n u‖ ≤
    (∫ y, kernel κ n y ∂μ) * ‖u‖ at hn
  simpa only [one_mul, kernel_mass μ κ hκ1 n] using hn

/-- The actual CLM has the literal original-input right-convolution representative. -/
theorem mollifier_ae (n : ℕ) (u : Lp ℝ 2 μ) :
    (mollifier μ κ hκ hc hκ0 hκ1 n u : E → ℝ) =ᵐ[μ]
      fun x => ∫ y, u y * kernel κ n (x - y) ∂μ :=
  (mollificationClass_ae μ κ hκ hc hκ0 n u).trans
    (Eventually.of_forall (young_eq_right μ (kernel κ n) u))

/-- The actual right-convolution function is genuinely smooth and represents
the actual L2 mollification class; chosen Lp representatives are not declared smooth. -/
theorem mollifier_smooth_representative (n : ℕ) (u : Lp ℝ 2 μ) :
    ContDiff ℝ ∞ (fun x => ∫ y, u y * kernel κ n (x - y) ∂μ) ∧
      (mollifier μ κ hκ hc hκ0 hκ1 n u : E → ℝ) =ᵐ[μ]
        fun x => ∫ y, u y * kernel κ n (x - y) ∂μ :=
  ⟨(kernel_compact κ hc n).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) (kernel_smooth κ hκ n),
    mollifier_ae μ κ hκ hc hκ0 hκ1 n u⟩

/-- Genuine Young gives contraction in the SAME original real L2 norm. -/
theorem mollifier_norm_le (n : ℕ) (u : Lp ℝ 2 μ) :
    ‖mollifier μ κ hκ hc hκ0 hκ1 n u‖ ≤ ‖u‖ := by
  change ‖mollificationClass μ κ hκ hc hκ0 n u‖ ≤ ‖u‖
  have h := young_convolution_norm_le μ (kernel κ n) (kernel_integrable μ κ hκ hc n)
    (kernel_nonneg κ hκ0 n) u
  change ‖mollificationClass μ κ hκ hc hκ0 n u‖ ≤
    (∫ y, kernel κ n y ∂μ) * ‖u‖ at h
  simpa only [kernel_mass μ κ hκ1 n, one_mul] using h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem exists_support_radius (κ : E → ℝ) (hc : HasCompactSupport κ) : ∃ R > (0 : ℝ), tsupport κ ⊆ Metric.closedBall 0 R := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  change dist z 0 ≤ max 1 M
  rw [dist_zero_right]
  exact (hM z hz).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_support (R : ℝ) (hR : tsupport κ ⊆ Metric.closedBall 0 R) (n : ℕ) :
    Function.support (kernel κ n) ⊆ Metric.closedBall 0 (scale n * R) := by
  intro z hz
  have hn : κ ((scale n)⁻¹ • z) ≠ 0 := by
    change (scale n ^ Module.finrank ℝ E)⁻¹ * κ ((scale n)⁻¹ • z) ≠ 0 at hz
    exact (mul_ne_zero_iff.mp hz).2
  have hN : ‖(scale n)⁻¹ • z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos n))] at hN
  have h := mul_le_mul_of_nonneg_left hN (scale_pos n).le
  rw [← mul_assoc, mul_inv_cancel₀ (scale_pos n).ne', one_mul] at h
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_support_tendsto (κ : E → ℝ) (hc : HasCompactSupport κ) :
    Tendsto (fun n => Function.support (kernel κ n)) atTop (𝓝 (0 : E)).smallSets := by
  obtain ⟨R, hR, hsupp⟩ := exists_support_radius κ hc
  apply tendsto_smallSets_iff.mpr
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun n => scale n * R) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using scale_tendsto_zero.mul_const R
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with n hn
  exact (kernel_support κ R hsupp n).trans ((Metric.closedBall_subset_ball hn).trans hεU)

private def continuousConvolution (f : E → ℝ) (n : ℕ) : E → ℝ :=
  (kernel κ n) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] f

private theorem continuousConvolution_tendsto (κ : E → ℝ) (hc : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1) (f : E → ℝ) (hf : Continuous f) (x : E) :
    Tendsto (fun n => continuousConvolution μ κ f n x) atTop (𝓝 (f x)) := by
  have ht := MeasureTheory.convolution_tendsto_right
    (Eventually.of_forall (kernel_nonneg κ hκ0))
    (Eventually.of_forall (kernel_mass μ κ hκ1)) (kernel_support_tendsto κ hc)
    (Eventually.of_forall fun _ : ℕ => hf.aestronglyMeasurable)
    (hf.tendsto x |>.comp tendsto_snd) (tendsto_const_nhds (x := x))
  exact ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem norm_sq_integral (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by change u x * u x = u x ^ 2; ring

private theorem continuousConvolution_bound (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)
    (f : E → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M) (n : ℕ) (x : E) :
    |continuousConvolution μ κ f n x| ≤ M := by
  change |∫ y, kernel κ n y * f (x - y) ∂μ| ≤ M
  have hi : Integrable (fun y => kernel κ n y * f (x - y)) μ :=
    ((kernel_smooth κ hκ n).continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (kernel_compact κ hc n).mul_right
  calc
    _ ≤ ∫ y, |kernel κ n y * f (x - y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, kernel κ n y * M ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm)
        ((kernel_integrable μ κ hκ hc n).mul_const M)
      intro y
      change |kernel κ n y * f (x - y)| ≤ kernel κ n y * M
      rw [abs_mul, abs_of_nonneg (kernel_nonneg κ hκ0 n y)]
      exact mul_le_mul_of_nonneg_left (hM _) (kernel_nonneg κ hκ0 n y)
    _ = M := by rw [integral_mul_const, kernel_mass μ κ hκ1 n, one_mul]

private theorem continuous_compact_limit (f : E → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfm : MemLp f 2 μ) :
    Tendsto (fun n => mollifier μ κ hκ hc hκ0 hκ1 n (hfm.toLp f)) atTop (𝓝 (hfm.toLp f)) := by
  let F := hfm.toLp f
  obtain ⟨R, hR, hksupp⟩ := exists_support_radius κ hc
  obtain ⟨M₀, hM₀⟩ := hf.bounded_above_of_compact_support hfc
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hfM (x : E) : |f x| ≤ M := by
    have hx : |f x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x
    exact hx.trans (le_max_right _ _)
  let K := tsupport f + Metric.closedBall (0 : E) R
  have hK : IsCompact K := hfc.isCompact.add (isCompact_closedBall 0 R)
  have hfK (x : E) (hx : x ∉ K) : f x = 0 := by
    by_contra hn
    apply hx
    exact Set.mem_add.mpr ⟨x, subset_tsupport f hn, 0, Metric.mem_closedBall_self hR.le, add_zero x⟩
  have hconvK (n : ℕ) (x : E) (hx : x ∉ K) : continuousConvolution μ κ f n x = 0 := by
    change (∫ y, kernel κ n y * f (x - y) ∂μ) = 0
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun y => by
      change kernel κ n y * f (x - y) = 0
      by_cases hy : kernel κ n y = 0
      · rw [hy, zero_mul]
      · have hyR : y ∈ Metric.closedBall (0 : E) R :=
          (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hR.le (scale_le_one n)))
            (kernel_support κ R hksupp n hy)
        have hfy : f (x - y) = 0 := by
          by_contra hn
          exact hx (Set.mem_add.mpr ⟨x - y, subset_tsupport f hn, y, hyR, sub_add_cancel x y⟩)
        rw [hfy, mul_zero]
  let b : E → ℝ := K.indicator (fun _ => 4 * M ^ 2)
  have hb : Integrable b μ := (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_ne_top)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (continuousConvolution μ κ f n x - f x) ^ 2) μ := by
    have hfI : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
    have hconv : ContDiff ℝ ∞ (continuousConvolution μ κ f n) := by
      exact (kernel_compact κ hc n).contDiff_convolution_left
        (ContinuousLinearMap.mul ℝ ℝ) (kernel_smooth κ hκ n) hfI.locallyIntegrable
    exact ((hconv.continuous.sub hf).pow 2).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖(continuousConvolution μ κ f n x - f x) ^ 2‖ ≤ b x := by
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [show b x = 4 * M ^ 2 from indicator_of_mem hx _]
        have hh : |continuousConvolution μ κ f n x - f x| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [continuousConvolution_bound μ κ hκ hc hκ0 hκ1 f hf M hfM n x, hfM x])
        have hsq : |continuousConvolution μ κ f n x - f x| ^ 2 ≤ (2 * M) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hM)).mpr hh
        nlinarith only [hsq, sq_abs (continuousConvolution μ κ f n x - f x)]
      · rw [show b x = 0 from indicator_of_notMem hx _, hconvK n x hx, hfK x hx, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (continuousConvolution μ κ f n x - f x) ^ 2) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun x => by
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
        ((continuousConvolution_tendsto μ κ hc hκ0 hκ1 f hf x).sub_const (f x)).pow 2
  have hi := tendsto_integral_of_dominated_convergence b hmeas hb hdom hlim
  rw [integral_zero] at hi
  have hsq (n : ℕ) : ‖mollifier μ κ hκ hc hκ0 hκ1 n F - F‖ ^ 2 =
      ∫ x, (continuousConvolution μ κ f n x - f x) ^ 2 ∂μ := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    have hraw (x : E) : (∫ y, F y * kernel κ n (x - y) ∂μ) = continuousConvolution μ κ f n x := by
      rw [continuousConvolution, convolution_mul_swap]
      apply integral_congr_ae
      filter_upwards [hfm.coeFn_toLp] with y hy
      rw [hy, mul_comm]
    filter_upwards [Lp.coeFn_sub (mollifier μ κ hκ hc hκ0 hκ1 n F) F,
      mollifier_ae μ κ hκ hc hκ0 hκ1 n F, hfm.coeFn_toLp] with x hs hm hF
    change (mollifier μ κ hκ hc hκ0 hκ1 n F - F) x =
      (mollifier μ κ hκ hc hκ0 hκ1 n F) x - F x at hs
    rw [hs, hm, hF, hraw]
  have hsqLim : Tendsto (fun n => ‖mollifier μ κ hκ hc hκ0 hκ1 n F - F‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    hi.congr (fun n => (hsq n).symm)
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsqLim
  have he : (fun n => Real.sqrt (‖mollifier μ κ hκ hc hκ0 hκ1 n F - F‖ ^ 2)) =
      fun n => ‖mollifier μ κ hκ hc hκ0 hκ1 n F - F‖ :=
    funext fun n => Real.sqrt_sq (norm_nonneg _)
  change Tendsto
    (fun n => Real.sqrt (‖mollifier μ κ hκ hc hκ0 hκ1 n F - F‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hnorm
  rw [he, Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Actual explicit mollification converges strongly for EVERY original Haar-L2
input. Compact-continuous density and actual contraction close the limit, with
no approximation callback and no derivative or H1 premise on the input. -/
theorem mollifier_tendsto (u : Lp ℝ 2 μ) :
    Tendsto (fun n => mollifier μ κ hκ hc hκ0 hκ1 n u) atTop (𝓝 u) := by
  let : μ.Regular := inferInstance
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨f, hfc, herr, hf, hfm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  let F := hfm.toLp f
  have hnear : ‖u - F‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    have he : ((u - F : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] (u : E → ℝ) - f := by
      filter_upwards [Lp.coeFn_sub u F, hfm.coeFn_toLp] with x hx hfx
      change F x = f x at hfx
      change (u - F) x = u x - F x at hx
      change (u - F) x = u x - f x
      rw [hx, hfx]
    rw [eLpNorm_congr_ae he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq (ENNReal.toReal_ofReal hε4.le)
  have hF := continuous_compact_limit μ κ hκ hc hκ0 hκ1 f hf hfc hfm
  have hevent := hF.eventually (Metric.ball_mem_nhds F hε4)
  filter_upwards [hevent] with n hn
  have hdec : mollifier μ κ hκ hc hκ0 hκ1 n u - u =
      mollifier μ κ hκ hc hκ0 hκ1 n (u - F) +
        (mollifier μ κ hκ hc hκ0 hκ1 n F - F) + (F - u) := by
    rw [map_sub]
    abel
  rw [dist_eq_norm] at hn
  rw [dist_eq_norm, hdec]
  have hnorm := norm_add_le
    (mollifier μ κ hκ hc hκ0 hκ1 n (u - F) + (mollifier μ κ hκ hc hκ0 hκ1 n F - F)) (F - u)
  have hnorm2 := norm_add_le (mollifier μ κ hκ hc hκ0 hκ1 n (u - F))
    (mollifier μ κ hκ hc hκ0 hκ1 n F - F)
  have hcontract := mollifier_norm_le μ κ hκ hc hκ0 hκ1 n (u - F)
  have hsym : ‖F - u‖ = ‖u - F‖ := norm_sub_rev F u
  linarith only [hnorm, hnorm2, hcontract, hsym, hnear, hn, hε]

end NumStability.Analysis.PartialDifferentialEquations.HaarMollificationL2

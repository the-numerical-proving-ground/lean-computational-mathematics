import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation
import ComputationalMathematics.Analysis.PartialDifferentialEquations.HaarMollificationL2
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong fixed-input first-order Friedrichs commutator convergence

This is strong convergence for each fixed original Haar-L2
input as the positive real scale tends to zero, not operator-norm convergence.
The actual coefficient is globally smooth and compactly supported; the kernel
is genuinely smooth, compact, nonnegative and has actual Haar integral one.

Pinned compact smooth L2 density gives actual compact smooth dense inputs,
whose actual directional derivatives are compact continuous and hence L2.
Genuine compact-test Haar integration by parts identifies the commutator on
these inputs with a*J_delta(D_v f)-J_delta(a*D_v f). Actual shrinking kernel
support and Haar dilation give pointwise approximation. A common compact
support and actual uniform scalar bounds derive L2 convergence by dominated
convergence. The already proved uniform Friedrichs bound and actual input
linearity extend this to every original L2 input, with no H1/differentiability,
convergence, density, PDE or commutator profile supplied as a premise.

All original finite-dimensional model/Haar/L2 norms and finite dimension zero
are retained. No global norm instance is introduced. No weak geometric lift,
graph-core approximation, nonlinear closure, heat or Source claim is made.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal Convolution Pointwise

namespace NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutatorStrong

open FriedrichsCommutator FriedrichsCommutatorL2 FriedrichsKernelDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem positive_scales : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin

private theorem small_scales : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 := by
  filter_upwards [positive_scales, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with δ hδ h1
  exact ⟨hδ, h1.le⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bounded_compact (f : E → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ M ≥ (0 : ℝ), ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have hMx : ∀ x, |f x| ≤ M := fun x => by
    simpa only [Real.norm_eq_abs] using hM x
  exact ⟨max 0 M, le_max_left _ _, fun x => (hMx x).trans (le_max_right _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem derivative_bound (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ∃ A ≥ (0 : ℝ), ∀ x, ‖fderiv ℝ a x‖ ≤ A := by
  obtain ⟨A, hA⟩ := (ha.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  exact ⟨max 0 A, le_max_left _ _, fun x => (hA x).trans (le_max_right _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def coefficientBound (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ℝ := (derivative_bound a ha hc).choose

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficientBound_nonneg (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : 0 ≤ coefficientBound a ha hc :=
  (derivative_bound a ha hc).choose_spec.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coefficientBound_spec (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ∀ x, ‖fderiv ℝ a x‖ ≤ coefficientBound a ha hc :=
  (derivative_bound a ha hc).choose_spec.2

/-- The genuine class of the literal distributional commutator on positive
scales, extended by zero only on nonpositive scales outside the limit filter. -/
def commutatorClass (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ) (v : E) (δ : ℝ)
    (w : Lp ℝ 2 μ) : Lp ℝ 2 μ := by
  by_cases hδ : 0 < δ
  · exact (commutator_memLp μ a (scaledKernel κ δ) ha (scaledKernel_contDiff κ hκ δ)
      (scaledKernel_hasCompactSupport κ hcκ hδ) (coefficientBound a ha hca)
      (coefficientBound_nonneg a ha hca) (coefficientBound_spec a ha hca) w v).toLp
        (commutator μ a (scaledKernel κ δ) w v)
  · exact 0

private theorem class_ae (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ) (v : E) {δ : ℝ} (hδ : 0 < δ)
    (w : Lp ℝ 2 μ) :
    (commutatorClass μ a κ ha hca hκ hcκ v δ w : E → ℝ) =ᵐ[μ]
      commutator μ a (scaledKernel κ δ) w v := by
  unfold commutatorClass
  rw [dite_eq_left hδ]
  exact MemLp.coeFn_toLp _

/-- The actual existing scale-invariant Friedrichs estimate supplies ONE
nonnegative bound before the input and the positive scale are chosen. -/
theorem exists_uniform_bound (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ) (v : E) :
    ∃ B ≥ (0 : ℝ), ∀ w : Lp ℝ 2 μ, ∀ δ : ℝ, 0 < δ →
      ‖commutatorClass μ a κ ha hca hκ hcκ v δ w‖ ≤ B * ‖w‖ := by
  let A := coefficientBound a ha hca
  let B := A * ∫ z, controlKernel κ v z ∂μ
  have hB : 0 ≤ B := mul_nonneg (coefficientBound_nonneg a ha hca)
    (integral_nonneg fun z => add_nonneg
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  refine ⟨B, hB, fun w δ hδ => ?_⟩
  have hn := commutator_scaled_norm_le μ a κ ha hκ hcκ A
    (coefficientBound_nonneg a ha hca) (coefficientBound_spec a ha hca) w hδ v
  simpa only [commutatorClass, dite_eq_left hδ, B, A, mul_assoc] using hn

private theorem raw_sub (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) (u w : Lp ℝ 2 μ) (v x : E) :
    commutator μ a ρ (u - w) v x = commutator μ a ρ u v x - commutator μ a ρ w v x := by
  rw [commutator_integral_formula μ a ρ ha hρ hcρ,
    commutator_integral_formula μ a ρ ha hρ hcρ,
    commutator_integral_formula μ a ρ ha hρ hcρ]
  calc
    _ = ∫ y, u y * commutatorKernel a ρ v x y - w y * commutatorKernel a ρ v x y ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u w] with y hy
      change (u - w) y = u y - w y at hy
      rw [hy, sub_mul]
    _ = _ := integral_sub
      (commutator_integrands_integrable μ a ρ ha hρ hcρ u v x).2.2
      (commutator_integrands_integrable μ a ρ ha hρ hcρ w v x).2.2

private theorem class_sub (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ) (v : E) {δ : ℝ} (hδ : 0 < δ)
    (u w : Lp ℝ 2 μ) :
    commutatorClass μ a κ ha hca hκ hcκ v δ (u - w) =
      commutatorClass μ a κ ha hca hκ hcκ v δ u -
        commutatorClass μ a κ ha hca hκ hcκ v δ w := by
  apply Lp.ext
  filter_upwards [class_ae μ a κ ha hca hκ hcκ v hδ (u - w),
    class_ae μ a κ ha hca hκ hcκ v hδ u, class_ae μ a κ ha hca hκ hcκ v hδ w,
    Lp.coeFn_sub (commutatorClass μ a κ ha hca hκ hcκ v δ u)
      (commutatorClass μ a κ ha hca hκ hcκ v δ w)] with x hs hu hw hd
  change (commutatorClass μ a κ ha hca hκ hcκ v δ u -
      commutatorClass μ a κ ha hca hκ hcκ v δ w) x = _ at hd
  rw [hs, hd]
  change FriedrichsCommutator.commutator μ a (scaledKernel κ δ) (u - w) v x =
    commutatorClass μ a κ ha hca hκ hcκ v δ u x -
      commutatorClass μ a κ ha hca hκ hcκ v δ w x
  rw [hu, hw]
  exact raw_sub μ a (scaledKernel κ δ) ha (scaledKernel_contDiff κ hκ δ)
    (scaledKernel_hasCompactSupport κ hcκ hδ) u w v x

private def rightConv (κ : E → ℝ) (δ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y * scaledKernel κ δ (x - y) ∂μ

private theorem rightConv_left (κ : E → ℝ) (δ : ℝ) (f : E → ℝ) (x : E) :
    rightConv μ κ δ f x = ∫ y, scaledKernel κ δ y * f (x - y) ∂μ := by
  change (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] scaledKernel κ δ) x = _
  calc
    _ = ∫ y, f (x - y) * scaledKernel κ δ y ∂μ := convolution_mul_swap
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_nonneg (κ : E → ℝ) (hκ0 : ∀ x, 0 ≤ κ x) {δ : ℝ} (hδ : 0 < δ)
    (x : E) : 0 ≤ scaledKernel κ δ x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le _)) (hκ0 _)

private theorem scaled_mass (κ : E → ℝ) (hκ1 : (∫ x, κ x ∂μ) = 1)
    {δ : ℝ} (hδ : 0 < δ) : (∫ x, scaledKernel κ δ x ∂μ) = 1 := by
  unfold scaledKernel
  rw [integral_const_mul, integral_comp_inv_smul_of_nonneg μ κ hδ.le]
  change (δ ^ Module.finrank ℝ E)⁻¹ * (δ ^ Module.finrank ℝ E * ∫ x, κ x ∂μ) = 1
  rw [hκ1, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem support_radius (κ : E → ℝ) (hcκ : HasCompactSupport κ) :
    ∃ R > (0 : ℝ), tsupport κ ⊆ Metric.closedBall 0 R := by
  obtain ⟨M, hM⟩ := hcκ.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩
  change dist z 0 ≤ max 1 M
  rw [dist_zero_right]
  exact (hM z hz).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_support (κ : E → ℝ) (R : ℝ)
    (hR : tsupport κ ⊆ Metric.closedBall 0 R) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (scaledKernel κ δ) ⊆ Metric.closedBall 0 (δ * R) := by
  intro z hz
  have hn : κ (δ⁻¹ • z) ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hN : ‖δ⁻¹ • z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hN
  have hh := mul_le_mul_of_nonneg_left hN hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hh
  simpa only [Metric.mem_closedBall, dist_zero_right] using hh

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_support_tendsto (κ : E → ℝ) (hcκ : HasCompactSupport κ) :
    Tendsto (fun δ : ℝ => Function.support (scaledKernel κ δ)) (𝓝[>] 0) (𝓝 (0 : E)).smallSets := by
  obtain ⟨R, hR, hs⟩ := support_radius κ hcκ
  apply tendsto_smallSets_iff.mpr
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun δ : ℝ => δ * R) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using!
      (((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        inf_le_left).mul_const R)
  filter_upwards [positive_scales, ht.eventually (Iio_mem_nhds hε)] with δ hδ hδε
  exact (scaled_support κ R hs hδ).trans ((Metric.closedBall_subset_ball hδε).trans hεU)

private theorem rightConv_tendsto (κ : E → ℝ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)
    (f : E → ℝ) (hf : Continuous f) (x : E) :
    Tendsto (fun δ : ℝ => rightConv μ κ δ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hn : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z, 0 ≤ scaledKernel κ δ z :=
    positive_scales.mono fun δ hδ => scaled_nonneg κ hκ0 hδ
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∫ z, scaledKernel κ δ z ∂μ) = 1 :=
    positive_scales.mono fun δ hδ => scaled_mass μ κ hκ1 hδ
  have hh := convolution_tendsto_right hn hm (scaled_support_tendsto κ hcκ)
    (Eventually.of_forall fun _ : ℝ => hf.aestronglyMeasurable)
    (hf.tendsto x |>.comp tendsto_snd) (tendsto_const_nhds (x := x))
  exact hh.congr (fun δ => (rightConv_left μ κ δ f x).symm)

private theorem rightConv_bound (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hcκ : HasCompactSupport κ) (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)
    (f : E → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (x : E) : |rightConv μ κ δ f x| ≤ M := by
  rw [rightConv_left]
  have hs := scaledKernel_contDiff κ hκ δ
  have hc := scaledKernel_hasCompactSupport κ hcκ hδ
  have hi : Integrable (fun y => scaledKernel κ δ y * f (x - y)) μ :=
    (hs.continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hc.mul_right
  calc
    _ ≤ ∫ y, |scaledKernel κ δ y * f (x - y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, scaledKernel κ δ y * M ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm)
        ((hs.continuous.integrable_of_hasCompactSupport hc).mul_const M)
      intro y
      change |scaledKernel κ δ y * f (x - y)| ≤ scaledKernel κ δ y * M
      rw [abs_mul, abs_of_nonneg (scaled_nonneg κ hκ0 hδ y)]
      exact mul_le_mul_of_nonneg_left (hM _) (scaled_nonneg κ hκ0 hδ y)
    _ = M := by rw [integral_mul_const, scaled_mass μ κ hκ1 hδ, one_mul]

private theorem rightConv_zero_off (κ : E → ℝ) (R : ℝ) (hR : 0 < R)
    (hs : tsupport κ ⊆ Metric.closedBall 0 R) (f : E → ℝ) (K : Set E) (hfK : tsupport f ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : E)
    (hx : x ∉ K + Metric.closedBall (0 : E) R) : rightConv μ κ δ f x = 0 := by
  rw [rightConv_left]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun y => by
    change scaledKernel κ δ y * f (x - y) = 0
    by_cases hy : scaledKernel κ δ y = 0
    · rw [hy, zero_mul]
    · have hyR : y ∈ Metric.closedBall (0 : E) R :=
        (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hR.le hδ1))
          (scaled_support κ R hs hδ hy)
      have hfy : f (x - y) = 0 := by
        by_contra hne
        exact hx (Set.mem_add.mpr ⟨x - y, hfK (subset_tsupport f hne), y, hyR, sub_add_cancel x y⟩)
      rw [hfy, mul_zero]

omit [FiniteDimensional ℝ E] in
private theorem rightConv_continuous (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hcκ : HasCompactSupport κ) (f : E → ℝ) (hf : Continuous f) (hcf : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 < δ) : Continuous (rightConv μ κ δ f) :=
  ((scaledKernel_hasCompactSupport κ hcκ hδ).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (hf.integrable_of_hasCompactSupport hcf).locallyIntegrable
    (scaledKernel_contDiff κ hκ δ)).continuous

/-- Actual compact-test IBP identifies the commutator of a genuinely compact
smooth dense input with the difference of the two actual mollifications. -/
theorem commutator_on_compact_smooth (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (G : Lp ℝ 2 μ) (f : E → ℝ) (hG : (G : E → ℝ) =ᵐ[μ] f)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (v x : E) :
    commutator μ a ρ G v x =
      a x * (∫ y, fderiv ℝ f y v * ρ (x - y) ∂μ) -
        ∫ y, a y * fderiv ℝ f y v * ρ (x - y) ∂μ := by
  let D : E → ℝ := fun y => fderiv ℝ f y v
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport D := hcf.fderiv_apply ℝ v
  let ψ : E → ℝ := fun y => ρ (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have hD2 : MemLp D 2 μ := hD.memLp_of_hasCompactSupport hcD
  have hDψ : Integrable (fun y => D y * ψ y) μ := by
    simpa only [smul_eq_mul, mul_comm] using
      (hD2.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hψ.continuous hcψ
  have hψD (y : E) : fderiv ℝ ψ y v = -fderiv ℝ ρ (x - y) v := by
    have hd := kernelTest_fderiv_apply (fun _ : E => (1 : ℝ)) ρ contDiff_const hρ v x y
    have htest : kernelTest (fun _ : E => (1 : ℝ)) ρ x = ψ := by
      funext z
      change (1 : ℝ) * ρ (x - z) = ρ (x - z)
      exact one_mul _
    have hc : fderiv ℝ (fun _ : E => (1 : ℝ)) y = (0 : E →L[ℝ] ℝ) :=
      fderiv_const_apply (𝕜 := ℝ) (1 : ℝ)
    rw [htest, hc, zero_apply, zero_mul, one_mul, _root_.zero_sub] at hd
    exact hd
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v)
    hDψ
    ((hf.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hcf.mul_right)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcf.mul_right)
    (fun y _ => (hf.differentiable (by simp)) y) (fun y _ => (hψ.differentiable (by simp)) y)
  have hfirst : (∫ y, G y * fderiv ℝ ρ (x - y) v ∂μ) = ∫ y, D y * ρ (x - y) ∂μ := by
    have he : -(∫ y, f y * fderiv ℝ ρ (x - y) v ∂μ) = -(∫ y, D y * ρ (x - y) ∂μ) := by
      simpa only [hψD, mul_neg, integral_neg, ψ, D] using hI
    apply Eq.trans _ (neg_injective he)
    apply integral_congr_ae
    exact hG.mono fun y hy =>
      congrArg (fun r : ℝ => r * fderiv ℝ ρ (x - y) v) hy
  have ht := kernelTest_regular a ρ ha hρ hcρ x
  have hT := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v)
    (f := f) (g := kernelTest a ρ x)
    ((hD.mul ht.1.continuous).integrable_of_hasCompactSupport hcD.mul_right)
    ((hf.continuous.mul ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hcf.mul_right)
    ((hf.continuous.mul ht.1.continuous).integrable_of_hasCompactSupport hcf.mul_right)
    (fun y _ => (hf.differentiable (by simp)) y) (fun y _ => (ht.1.differentiable (by simp)) y)
  have hweak : weakDirectional μ G v (kernelTest a ρ x) =
      ∫ y, a y * D y * ρ (x - y) ∂μ := by
    unfold weakDirectional
    have he : (∫ y, G y * fderiv ℝ (kernelTest a ρ x) y v ∂μ) =
        ∫ y, f y * fderiv ℝ (kernelTest a ρ x) y v ∂μ :=
      integral_congr_ae (hG.mono fun y hy =>
        congrArg (fun r : ℝ => r * fderiv ℝ (kernelTest a ρ x) y v) hy)
    rw [he, hT, neg_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change D y * (a y * ρ (x - y)) = a y * D y * ρ (x - y)
      ring
  rw [FriedrichsCommutator.commutator, hfirst, hweak]

private theorem compact_smooth_limit (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1) (v : E)
    (G : Lp ℝ 2 μ) (f : E → ℝ) (hG : (G : E → ℝ) =ᵐ[μ] f)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    Tendsto (fun δ => commutatorClass μ a κ ha hca hκ hcκ v δ G) (𝓝[>] 0) (𝓝 0) := by
  let D : E → ℝ := fun y => fderiv ℝ f y v
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport D := hcf.fderiv_apply ℝ v
  have had : Continuous (fun y => a y * D y) := ha.continuous.mul hD
  have hcad : HasCompactSupport (fun y => a y * D y) := hcD.mul_left
  obtain ⟨Ma, hMa, hba⟩ := bounded_compact a ha.continuous hca
  obtain ⟨Md, hMd, hbd⟩ := bounded_compact D hD hcD
  obtain ⟨Mad, hMad, hbad⟩ := bounded_compact (fun y => a y * D y) had hcad
  obtain ⟨R, hR, hsupport⟩ := support_radius κ hcκ
  let K := tsupport D + Metric.closedBall (0 : E) R
  have hK : IsCompact K := hcD.isCompact.add (isCompact_closedBall 0 R)
  let M := Ma * Md + Mad
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hMa hMd) hMad
  let F : ℝ → E → ℝ := fun δ x =>
    a x * rightConv μ κ δ D x - rightConv μ κ δ (fun y => a y * D y) x
  have hlim (x : E) : Tendsto (fun δ => F δ x) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h1 := (rightConv_tendsto μ κ hcκ hκ0 hκ1 D hD x).const_mul (a x)
    have h2 := rightConv_tendsto μ κ hcκ hκ0 hκ1 (fun y => a y * D y) had x
    simpa only [F, _root_.sub_self] using h1.sub h2
  let b : E → ℝ := K.indicator (fun _ => M ^ 2)
  have hb : Integrable b μ := (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_ne_top)
  have hmeas : ∀ᶠ δ : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun x => F δ x ^ 2) μ := by
    filter_upwards [positive_scales] with δ hδ
    exact (((ha.continuous.mul (rightConv_continuous μ κ hκ hcκ D hD hcD hδ)).sub
      (rightConv_continuous μ κ hκ hcκ (fun y => a y * D y) had hcad hδ)).pow 2).aestronglyMeasurable
  have hdom : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, ‖F δ x ^ 2‖ ≤ b x := by
    filter_upwards [small_scales] with δ hδ
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [show b x = M ^ 2 from indicator_of_mem hx _]
        have h1 := rightConv_bound μ κ hκ hcκ hκ0 hκ1 D hD Md hbd hδ.1 x
        have h2 := rightConv_bound μ κ hκ hcκ hκ0 hκ1 (fun y => a y * D y) had Mad hbad hδ.1 x
        have hh : |F δ x| ≤ M := by
          change |a x * rightConv μ κ δ D x - rightConv μ κ δ (fun y => a y * D y) x| ≤ M
          calc
            _ ≤ |a x| * |rightConv μ κ δ D x| + |rightConv μ κ δ (fun y => a y * D y) x| := by
              simpa only [abs_mul] using abs_sub (a x * rightConv μ κ δ D x)
                (rightConv μ κ δ (fun y => a y * D y) x)
            _ ≤ Ma * Md + Mad := add_le_add (mul_le_mul (hba x) h1 (abs_nonneg _) hMa) h2
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hh
      · have h1 := rightConv_zero_off μ κ R hR hsupport D (tsupport D) (fun _ hx => hx)
          hδ.1 hδ.2 x hx
        have h2 := rightConv_zero_off μ κ R hR hsupport (fun y => a y * D y) (tsupport D)
          tsupport_mul_subset_right hδ.1 hδ.2 x hx
        rw [show b x = 0 from indicator_of_notMem hx _]
        change (a x * rightConv μ κ δ D x -
          rightConv μ κ δ (fun y => a y * D y) x) ^ 2 ≤ 0
        rw [h1, h2]
        norm_num
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun δ => F δ x ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun x => by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using (hlim x).pow 2
  have hi := tendsto_integral_filter_of_dominated_convergence b hmeas hdom hb hAE
  rw [integral_zero] at hi
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖ ^ 2 = ∫ x, F δ x ^ 2 ∂μ := by
    filter_upwards [positive_scales] with δ hδ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [class_ae μ a κ ha hca hκ hcκ v hδ G] with x hx
    rw [hx, commutator_on_compact_smooth μ a (scaledKernel κ δ) ha
      (scaledKernel_contDiff κ hκ δ) (scaledKernel_hasCompactSupport κ hcκ hδ) G f hG hf hcf v x]
    change F δ x * F δ x = F δ x ^ 2
    ring
  have hsq : Tendsto (fun δ => ‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖ ^ 2)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.congr' (hs.mono fun δ h => h.symm) hi
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have he : (fun δ => Real.sqrt (‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖ ^ 2)) =
      (fun δ => ‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖) :=
    funext fun δ => Real.sqrt_sq (norm_nonneg _)
  change Tendsto
    (fun δ => Real.sqrt (‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖ ^ 2))
    (𝓝[>] 0) (𝓝 (Real.sqrt (0 : ℝ))) at hn
  rw [he, Real.sqrt_zero] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [_root_.sub_zero] using hn

/-- For EVERY fixed original Haar-L2 input, the genuine first-order Friedrichs
commutator tends strongly to zero as the positive real dilation scale tends
to zero. Only ordinary actual smooth compact coefficient/kernel data occur. -/
theorem commutator_tendsto_zero (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)
    (v : E) (w : Lp ℝ 2 μ) :
    Tendsto (fun δ => commutatorClass μ a κ ha hca hκ hcκ v δ w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_bound μ a κ ha hca hκ hcκ v
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2 * (B + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hdense := (Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  obtain ⟨G, ⟨f, hG, hfcompact, hfsmooth⟩, hnear⟩ := hdense.exists_dist_lt w hη
  have hsmall := (compact_smooth_limit μ a κ ha hca hκ hcκ hκ0 hκ1 v G f hG hfsmooth hfcompact).eventually
    (Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) (half_pos hε))
  filter_upwards [positive_scales, hsmall] with δ hδ hGδ
  have he : commutatorClass μ a κ ha hca hκ hcκ v δ w =
      commutatorClass μ a κ ha hca hκ hcκ v δ (w - G) +
        commutatorClass μ a κ ha hca hκ hcκ v δ G := by
    rw [class_sub μ a κ ha hca hκ hcκ v hδ]
    abel
  have hwG : ‖w - G‖ < η := by simpa only [dist_eq_norm] using hnear
  have hG0 : ‖commutatorClass μ a κ ha hca hκ hcκ v δ G‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hGδ
  have hηeq : 2 * (B + 1) * η = ε := by
    dsimp only [η]
    field_simp [ne_of_gt (show 0 < B + 1 by linarith)]
  have hcoef : B * η ≤ ε / 2 := by nlinarith only [hηeq, hη]
  have hmain : ‖commutatorClass μ a κ ha hca hκ hcκ v δ (w - G)‖ ≤ ε / 2 :=
    (hbound (w - G) δ hδ).trans
      ((mul_le_mul_of_nonneg_left hwG.le hB).trans hcoef)
  rw [dist_zero_right, he]
  exact (norm_add_le _ _).trans_lt (by
    simpa only [add_halves] using add_lt_add_of_le_of_lt hmain hG0)

/-- In particular the literal existing kernel scales 1/(k+1) have the same
strong fixed-input commutator limit, retaining empty finite coordinate types. -/
theorem commutator_chosen_scales_tendsto_zero (a κ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)
    (v : E) (w : Lp ℝ 2 μ) :
    Tendsto (fun k => commutatorClass μ a κ ha hca hκ hcκ v
      (HaarMollificationL2.scale k) w) atTop (𝓝 0) := by
  apply (commutator_tendsto_zero μ a κ ha hca hκ hcκ hκ0 hκ1 v w).comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨HaarMollificationL2.scale_tendsto_zero,
      Eventually.of_forall HaarMollificationL2.scale_pos⟩

end NumStability.Analysis.PartialDifferentialEquations.FriedrichsCommutatorStrong

import ComputationalMathematics.Analysis.PartialDifferentialEquations.DivergenceMollifierCommutator
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Actual local support and interval control of Haar mollification

The original L2 input is arbitrary. Genuine positive compact kernels, their
actual Haar mass and shrinking support give local interval preservation and
support containment, uniformly on compact sets. No pointwise regularity of
the input or smoothing, support or interval profile is supplied as a premise.
The same original Haar/Lp/norms and all finite dimensions, including zero,
are retained. Global manifold gluing and bounded graph core remain later.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal

namespace NumStability.Analysis.PartialDifferentialEquations.HaarMollificationLocalControl

open FriedrichsKernelDilation HaarMollificationL2 DivergenceMollifierCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
omit [NormedSpace ℝ E] in
private theorem support_radius (κ : E → ℝ) (hcκ : HasCompactSupport κ) :
    ∃ R > (0 : ℝ), tsupport κ ⊆ Metric.closedBall 0 R := by
  obtain ⟨M, hM⟩ := hcκ.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y hy
  simpa only [Metric.mem_closedBall, dist_zero_right] using!
    (hM y hy).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_support_bound (κ : E → ℝ) (R : ℝ)
    (hR : tsupport κ ⊆ Metric.closedBall 0 R) (k : ℕ) :
    Function.support (kernel κ k) ⊆ Metric.closedBall 0 (scale k * R) := by
  intro y hy
  have hn : κ ((scale k)⁻¹ • y) ≠ 0 := (mul_ne_zero_iff.mp hy).2
  have hN : ‖(scale k)⁻¹ • y‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos k))] at hN
  have h := mul_le_mul_of_nonneg_left hN (scale_pos k).le
  rw [← mul_assoc, mul_inv_cancel₀ (scale_pos k).ne', one_mul] at h
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem kernel_nonnegative (κ : E → ℝ) (hκ0 : ∀ y, 0 ≤ κ y) (k : ℕ) (y : E) :
    0 ≤ kernel κ k y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (scale_pos k).le _)) (hκ0 _)

private theorem kernel_unit_mass (κ : E → ℝ) (hκ1 : (∫ y, κ y ∂μ) = 1) (k : ℕ) :
    (∫ y, kernel κ k y ∂μ) = 1 := by
  change (∫ y, (scale k ^ Module.finrank ℝ E)⁻¹ * κ ((scale k)⁻¹ • y) ∂μ) = 1
  rw [integral_const_mul, integral_comp_inv_smul_of_nonneg μ κ (scale_pos k).le]
  change (scale k ^ Module.finrank ℝ E)⁻¹ *
    (scale k ^ Module.finrank ℝ E * ∫ y, κ y ∂μ) = 1
  rw [hκ1, mul_one, inv_mul_cancel₀ (pow_ne_zero _ (scale_pos k).ne')]

/-- A true positive compact unit-mass kernel preserves any interval whenever
the SAME original input has those bounds wherever this translated kernel is
nonzero. The input need not be smooth or bounded away from that region. -/
theorem mollify_mem_Icc_of_local_ae_bounds
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : (∫ y, ρ y ∂μ) = 1)
    (w : Lp ℝ 2 μ) (a b : ℝ) (x : E)
    (hw : ∀ᵐ y ∂μ, ρ (x - y) ≠ 0 → w y ∈ Icc a b) :
    mollify μ ρ w x ∈ Icc a b := by
  have hk : Integrable (fun y => ρ (x - y)) μ :=
    (hρ.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hcρ.comp_homeomorph (Homeomorph.subLeft x))
  have hm : (∫ y, ρ (x - y) ∂μ) = 1 :=
    (integral_sub_left_eq_self ρ μ x).trans hρ1
  have hi : Integrable (fun y => w y * ρ (x - y)) μ :=
    hcρ.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      ((Lp.memLp w).locallyIntegrable (by norm_num)) hρ.continuous x
  have hb : ∀ᵐ y ∂μ, a * ρ (x - y) ≤ w y * ρ (x - y) ∧
      w y * ρ (x - y) ≤ b * ρ (x - y) := by
    filter_upwards [hw] with y hy
    by_cases hz : ρ (x - y) = 0
    · simp only [hz, mul_zero, le_refl, and_self]
    · exact ⟨mul_le_mul_of_nonneg_right (hy hz).1 (hρ0 _),
        mul_le_mul_of_nonneg_right (hy hz).2 (hρ0 _)⟩
  have hl := integral_mono_ae (hk.const_mul a) hi (hb.mono fun y hy => hy.1)
  have hu := integral_mono_ae hi (hk.const_mul b) (hb.mono fun y hy => hy.2)
  rw [integral_const_mul, hm, mul_one] at hl hu
  exact ⟨hl, hu⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsAddHaarMeasure μ] in
/-- Uniform compact-set contact for the actual chosen shrinking kernels.
No kernel-contact or shrinking-support assertion is a premise. -/
theorem eventually_kernel_contact (κ : E → ℝ) (hcκ : HasCompactSupport κ)
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ y : E, kernel κ k (x - y) ≠ 0 → y ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨R, hR, hsR⟩ := support_radius κ hcκ
  have ht : Tendsto (fun k => scale k * R) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using scale_tendsto_zero.mul_const R
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  intro x hx y hy
  have hn : dist y x ≤ scale k * R := by
    have hb := kernel_support_bound κ R hsR k hy
    simpa only [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] using hb
  exact hεU (Metric.mem_cthickening_of_dist_le y x ε K hx (hn.trans hk.le))

/-- Local AE interval bounds on an open neighborhood give one index after
which every actual smooth convolution obeys the bounds at every point of K.
All exceptional sets remain AE sets for the original Haar law. -/
theorem eventually_mollify_mem_Icc_on_compact
    (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂μ) = 1)
    (w : Lp ℝ 2 μ) (a b : ℝ) (K U : Set E)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hw : ∀ᵐ y ∂μ.restrict U, w y ∈ Icc a b) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, mollify μ (kernel κ k) w x ∈ Icc a b := by
  have hglobal : ∀ᵐ y ∂μ, y ∈ U → w y ∈ Icc a b :=
    (ae_restrict_iff' hU.measurableSet).mp hw
  filter_upwards [eventually_kernel_contact κ hcκ K U hK hU hKU] with k hk
  intro x hx
  apply mollify_mem_Icc_of_local_ae_bounds μ (kernel κ k)
    (scaledKernel_contDiff κ hκ (scale k))
    (scaledKernel_hasCompactSupport κ hcκ (scale_pos k))
    (kernel_nonnegative κ hκ0 k) (kernel_unit_mass μ κ hκ1 k) w a b x
  filter_upwards [hglobal] with y hy
  intro hn
  exact hy (hk x hx y hn)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
/-- The actual convolution has no support outside the closed thickening of
the input's AE support by the true kernel radius. No smooth representative
of the original input is assumed. K may be empty or nonmeasurable. -/
theorem mollify_tsupport_subset_cthickening
    (ρ : E → ℝ) (w : Lp ℝ 2 μ) (K : Set E) (r : ℝ)
    (hρ : Function.support ρ ⊆ Metric.closedBall 0 r)
    (hw : ∀ᵐ y ∂μ, y ∉ K → w y = 0) :
    tsupport (mollify μ ρ w) ⊆ Metric.cthickening r K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_contra hn
  apply hx
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with y hy
  change w y * ρ (x - y) = 0
  by_cases hKy : y ∈ K
  · have hz : ρ (x - y) = 0 := by
      by_contra hne
      apply hn
      apply Metric.mem_cthickening_of_dist_le x y r K hKy
      simpa only [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] using hρ hne
    rw [hz, mul_zero]
  · rw [hy hKy, zero_mul]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
/-- A compact AE-supported original input has all sufficiently late actual
smooth convolutions supported INSIDE any chosen open neighborhood of K. -/
theorem eventually_mollify_tsupport_subset
    (κ : E → ℝ) (hcκ : HasCompactSupport κ) (w : Lp ℝ 2 μ)
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hw : ∀ᵐ y ∂μ, y ∉ K → w y = 0) :
    ∀ᶠ k : ℕ in atTop, tsupport (mollify μ (kernel κ k) w) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨R, hR, hsR⟩ := support_radius κ hcκ
  have ht : Tendsto (fun k => scale k * R) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using scale_tendsto_zero.mul_const R
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  exact (mollify_tsupport_subset_cthickening μ (kernel κ k) w K ε
    ((kernel_support_bound κ R hsR k).trans (Metric.closedBall_subset_closedBall hk.le)) hw).trans hεU

omit [BorelSpace E] [IsAddHaarMeasure μ] in
/-- A single genuine compact set contains the supports of EVERY chosen
mollification of a compact AE-supported input, including the early indices. -/
theorem exists_common_compact_mollify_support
    (κ : E → ℝ) (hcκ : HasCompactSupport κ) (w : Lp ℝ 2 μ)
    (K : Set E) (hK : IsCompact K) (hw : ∀ᵐ y ∂μ, y ∉ K → w y = 0) :
    ∃ L : Set E, IsCompact L ∧ ∀ k : ℕ, tsupport (mollify μ (kernel κ k) w) ⊆ L := by
  obtain ⟨R, hR, hsR⟩ := support_radius κ hcκ
  refine ⟨Metric.cthickening R K, hK.cthickening (r := R), ?_⟩
  intro k
  exact mollify_tsupport_subset_cthickening μ (kernel κ k) w K R
    ((kernel_support_bound κ R hsR k).trans
      (Metric.closedBall_subset_closedBall (by nlinarith [scale_le_one k]))) hw

/-- A genuine even positive smooth compact Haar-unit-mass kernel exists in
every original finite-dimensional model, including dimension zero. Its true
support lies in the original norm's unit closed ball; no kernel profile or
normalization hypothesis is supplied. -/
theorem exists_symmetric_unit_mass_kernel :
    ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      (∀ y, 0 ≤ κ y) ∧ (∫ y, κ y ∂μ) = 1 ∧
      (∀ y, κ (-y) = κ y) ∧ tsupport κ ⊆ Metric.closedBall 0 1 := by
  let f : E → ℝ := ExistsContDiffBumpBase.u
  have hf : ContDiff ℝ ∞ f := ExistsContDiffBumpBase.u_smooth E
  have hcf : HasCompactSupport f := ExistsContDiffBumpBase.u_compact_support E
  have hf0 : ∀ y, 0 ≤ f y := ExistsContDiffBumpBase.u_nonneg
  have hI : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hcf
  have hm : 0 < ∫ y, f y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hf0 hI).mpr
    rw [show Function.support f = Metric.ball 0 1 from ExistsContDiffBumpBase.u_support E]
    exact Metric.measure_ball_pos μ 0 zero_lt_one
  let κ : E → ℝ := fun y => (∫ z, f z ∂μ)⁻¹ * f y
  refine ⟨κ, contDiff_const.mul hf, hcf.mul_left, ?_, ?_, ?_, ?_⟩
  · intro y
    exact mul_nonneg (inv_nonneg.mpr hm.le) (hf0 y)
  · change (∫ y, (∫ z, f z ∂μ)⁻¹ * f y ∂μ) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  · intro y
    exact congrArg (fun t : ℝ => (∫ z, f z ∂μ)⁻¹ * t) (ExistsContDiffBumpBase.u_neg y)
  · have hs : tsupport κ ⊆ tsupport f := tsupport_mul_subset_right
    apply hs.trans
    rw [tsupport, show Function.support f = Metric.ball 0 1 from
      ExistsContDiffBumpBase.u_support E, closure_ball 0 one_ne_zero]


end NumStability.Analysis.PartialDifferentialEquations.HaarMollificationLocalControl

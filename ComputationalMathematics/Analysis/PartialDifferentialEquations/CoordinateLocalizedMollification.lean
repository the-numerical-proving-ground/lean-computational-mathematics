import ComputationalMathematics.Geometry.Manifold.RiemannianChartWeakEquation
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation
import ComputationalMathematics.Analysis.PartialDifferentialEquations.DivergenceMollifierCommutator
import ComputationalMathematics.Geometry.Manifold.FiniteModelChartEllipticity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Order.Compact

/-!
# Genuine localization of the metric weak equation before an H1 estimate

A compactly localized original chart-density
L2 input is genuinely Haar-L2: the density lower bound is derived from actual
Gram positivity and compactness. A compact smooth translated dilated kernel is
an actual admissible chart test. The literal original distribution identity
then gives a genuine Haar-integrable localized mollified weak identity.

The actual first derivative of the localized mollification also gives an exact
matrix flux decomposition into the mollified distributional flux and the
explicit scalar Friedrichs commutators. No derivative of the input, H1 lift,
coercivity, integrability, mollified equation or commutator-convergence profile
is supplied. The remainder's uniform local L2 bound, cutoff energy estimate
and weak H1 identification remain explicit subsequent obligations. All original
norms and finite dimensions including zero are retained.

-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise ENNReal

namespace NumStability.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP
open NumStability.Geometry.Manifold.RiemannianChartWeakEquation
open FriedrichsCommutator FriedrichsCommutatorL2 FriedrichsKernelDilation
open NumStability.Geometry.Manifold.FiniteModelChartEllipticity (ellipticMatrix)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive density on a compact subchart derives a genuine Haar-L2 zero extension, with no local L2 comparison premise. -/
theorem compact_indicator_memLp
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (hKS : K ⊆ S)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S)) :
    MemLp (K.indicator w) 2 (Pi.basisFun ℝ ι).addHaar := by
  have hρ := (sqrt_det_contDiffOn G S hG hpos).continuousOn
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le' (hρ.mono hKS)
    (fun z hz => Real.sqrt_pos.mpr (hpos z (hKS hz)).det_pos)
  have hI : IntegrableOn (fun z => metricDensity G z * w z ^ 2) S
      (Pi.basisFun ℝ ι).addHaar :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ ι) S hS (metricDensity G) _ hρ
      (fun z hz => (Real.sqrt_pos.mpr (hpos z hz).det_pos).le)).mp
        (Lp.memLp w).integrable_sq
  have hIK := hI.mono_set hKS
  have hsq : IntegrableOn (fun z => w z ^ 2) K (Pi.basisFun ℝ ι).addHaar := by
    apply (hIK.const_mul c⁻¹).mono'
      (((Lp.stronglyMeasurable w).pow 2).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    change |w z ^ 2| ≤ c⁻¹ * (metricDensity G z * w z ^ 2)
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hmin z hz) (sq_nonneg (w z))) (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
  apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
  exact (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable w).aestronglyMeasurable).mpr hsq

/-- The actual localized Haar-L2 class is the zero extension just proved. -/
def localizedInput
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (hKS : K ⊆ S)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S)) : Lp ℝ 2 (Pi.basisFun ℝ ι).addHaar :=
  (compact_indicator_memLp G S hS hG hpos K hK hKS w).toLp (K.indicator w)

private theorem localizedInput_readout
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (hKS : K ⊆ S)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S)) :
    (localizedInput G S hS hG hpos K hK hKS w : CoordinateVector ι → ℝ) =ᵐ[
      (Pi.basisFun ℝ ι).addHaar] K.indicator w :=
  (compact_indicator_memLp G S hS hG hpos K hK hKS w).coeFn_toLp

private theorem divergence_support_subset (W : CoordinateVector ι → CoordinateVector ι) :
    tsupport (divergence W) ⊆ tsupport W := by
  apply closure_minimal _ (isClosed_tsupport W)
  intro z hz
  by_contra hn
  have hd : fderiv ℝ W z = 0 := fderiv_of_notMem_tsupport ℝ hn
  have hzero : divergence W z = 0 := by
    rw [divergence_eq_sum]
    simp only [hd, zero_apply, Pi.zero_apply, Finset.sum_const_zero]
  exact hz hzero

private theorem flux_support_subset
    (G : CoordinateVector ι → Matrix ι ι ℝ) (ψ : CoordinateVector ι → ℝ) :
    tsupport (metricFlux G ψ) ⊆ tsupport ψ :=
  (tsupport_smul_subset_right (metricDensity G) (metricGradient G ψ)).trans
    (metricGradient_tsupport_subset G ψ)

set_option backward.isDefEq.respectTransparency false in
private theorem flux_contDiff_compact
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (ψ : CoordinateVector ι → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ S) :
    ContDiff ℝ ∞ (metricFlux G ψ) ∧ HasCompactSupport (metricFlux G ψ) := by
  have hl : ContDiffOn ℝ ∞ (metricFlux G ψ) S :=
    (sqrt_det_contDiffOn G S hG hpos).smul
      (metricGradient_contDiffOn G ψ S hS hG hψ.contDiffOn hpos)
  have hsub := flux_support_subset G ψ
  refine ⟨?_, hc.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact hl.contDiffAt (hS.mem_nhds (hs hz))
  · have hn : z ∉ tsupport (metricFlux G ψ) := fun h => hz (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem divergence_continuous
    (W : CoordinateVector ι → CoordinateVector ι) (hW : ContDiff ℝ ∞ W) :
    Continuous (divergence W) := by
  have hD : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by simp)
  have hc : Continuous (fun z => ∑ i, fderiv ℝ W z (Pi.single i 1) i) := by
    apply continuous_finsetSum
    intro i _hi
    exact (continuous_apply i).comp (hD.clm_apply continuous_const)
  exact hc.congr (fun z => (divergence_eq_sum W z).symm)

private theorem testFactor_regular
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (ψ : CoordinateVector ι → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ S) :
    Continuous (fun z => metricDensity G z * ψ z - divergence (metricFlux G ψ) z) ∧
      tsupport (fun z => metricDensity G z * ψ z - divergence (metricFlux G ψ) z) ⊆ tsupport ψ := by
  have hρψsub : tsupport (fun z => metricDensity G z * ψ z) ⊆ tsupport ψ :=
    tsupport_mul_subset_right (f := metricDensity G) (g := ψ)
  have hρψlocal : ContinuousOn (fun z => metricDensity G z * ψ z) S :=
    (sqrt_det_contDiffOn G S hG hpos).continuousOn.mul hψ.continuous.continuousOn
  have hρψ : Continuous (fun z => metricDensity G z * ψ z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ S
    · exact hρψlocal.continuousAt (hS.mem_nhds hz)
    · have hn : z ∉ tsupport (fun y => metricDensity G y * ψ y) :=
        fun h => hz (hs (hρψsub h))
      exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hflux := flux_contDiff_compact G S hS hG hpos ψ hψ hc hs
  have hdivsub := (divergence_support_subset (metricFlux G ψ)).trans (flux_support_subset G ψ)
  exact ⟨hρψ.sub (divergence_continuous _ hflux.1),
    (tsupport_sub (fun z => metricDensity G z * ψ z) (divergence (metricFlux G ψ))).trans
      (union_subset hρψsub hdivsub)⟩

/-- The original literal weak equation implies a genuine Haar-integrable localized equation for every actual compact chart test; no integrability premise is needed. -/
theorem localized_weak_test
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (hKS : K ⊆ S)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S))
    (hw : ∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ z in S, w z * (metricDensity G z * ψ z - divergence (metricFlux G ψ) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0)
    (ψ : CoordinateVector ι → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ K) :
    Integrable (fun z => localizedInput G S hS hG hpos K hK hKS w z *
      (metricDensity G z * ψ z - divergence (metricFlux G ψ) z)) (Pi.basisFun ℝ ι).addHaar ∧
      (∫ z, localizedInput G S hS hG hpos K hK hKS w z *
        (metricDensity G z * ψ z - divergence (metricFlux G ψ) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0 := by
  let B : CoordinateVector ι → ℝ :=
    fun z => metricDensity G z * ψ z - divergence (metricFlux G ψ) z
  have hr := testFactor_regular G S hS hG hpos ψ hψ hc (hs.trans hKS)
  have hBc : HasCompactSupport B := hc.of_isClosed_subset (isClosed_tsupport _) hr.2
  have hI : Integrable (fun z => localizedInput G S hS hG hpos K hK hKS w z * B z)
      (Pi.basisFun ℝ ι).addHaar := by
    have hl := (Lp.memLp (localizedInput G S hS hG hpos K hK hKS w)).locallyIntegrable (by norm_num)
    simpa only [B, smul_eq_mul, mul_comm] using
      hl.integrable_smul_left_of_hasCompactSupport hr.1 hBc
  have he : (fun z => localizedInput G S hS hG hpos K hK hKS w z * B z) =ᵐ[
      (Pi.basisFun ℝ ι).addHaar] S.indicator (fun z => w z * B z) := by
    filter_upwards [localizedInput_readout G S hS hG hpos K hK hKS w] with z hz
    rw [hz]
    by_cases hKz : z ∈ K
    · rw [indicator_of_mem hKz, indicator_of_mem (hKS hKz)]
    · have hBz : B z = 0 := by
        by_contra h
        exact hKz (hs (hr.2 (subset_tsupport B h)))
      rw [indicator_of_notMem hKz]
      by_cases hSz : z ∈ S
      · simp only [indicator_of_mem hSz, hBz, mul_zero]
      · rw [indicator_of_notMem hSz, zero_mul]
  refine ⟨hI, ?_⟩
  rw [integral_congr_ae he, integral_indicator hS.measurableSet]
  exact hw ψ hψ hc (hs.trans hKS)

/-- The literal translated kernel, with its actual spatial derivative retained. -/
def translatedKernel (κ : CoordinateVector ι → ℝ) (x y : CoordinateVector ι) : ℝ := κ (x - y)

omit [DecidableEq ι] in
private theorem translated_kernel_ball_support
    (κ : CoordinateVector ι → ℝ) {R : ℝ} (hκ : tsupport κ ⊆ Metric.closedBall 0 R)
    (x : CoordinateVector ι) : tsupport (translatedKernel κ x) ⊆ Metric.closedBall x R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hz : x - y ∈ tsupport κ := subset_tsupport κ hy
  have hnorm : ‖x - y‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hκ hz
  simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm

/-- This is the actual localized mollified original distribution equation, at every kernel center whose true compact support stays in the chart. -/
theorem localized_mollified_equation
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S))
    (hw : ∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ z in S, w z * (metricDensity G z * ψ z - divergence (metricFlux G ψ) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) (R : ℝ) (hbound : tsupport κ ⊆ Metric.closedBall 0 R)
    (hball : Metric.closedBall x R ⊆ S) :
    Integrable (fun z => localizedInput G S hS hG hpos (Metric.closedBall x R)
      (isCompact_closedBall x R) hball w z *
      (metricDensity G z * κ (x - z) - divergence (metricFlux G (translatedKernel κ x)) z))
      (Pi.basisFun ℝ ι).addHaar ∧
      (∫ z, localizedInput G S hS hG hpos (Metric.closedBall x R)
        (isCompact_closedBall x R) hball w z *
        (metricDensity G z * κ (x - z) - divergence (metricFlux G (translatedKernel κ x)) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0 :=
  localized_weak_test G S hS hG hpos (Metric.closedBall x R) (isCompact_closedBall x R) hball w hw
    (translatedKernel κ x) (hκ.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft x)) (translated_kernel_ball_support κ hbound x)

omit [DecidableEq ι] in
/-- Compact support and actual chart openness construct a true admissible positive-scale interval; no support-radius or neighborhood callback is supplied. -/
theorem exists_admissible_scales
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (x : CoordinateVector ι) (hx : x ∈ S)
    (κ : CoordinateVector ι → ℝ) (hc : HasCompactSupport κ) :
    ∃ R δ₀ : ℝ, 0 < R ∧ 0 < δ₀ ∧ tsupport κ ⊆ Metric.closedBall 0 R ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → Metric.closedBall x (δ * R) ⊆ S := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R : ℝ := max 1 M
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS x hx
  refine ⟨R, r / R, hR, div_pos hr hR, ?_, ?_⟩
  · intro z hz
    change dist z 0 ≤ R
    rw [dist_zero_right]
    exact (hM z hz).trans (le_max_right 1 M)
  · intro δ _hδ hδ₀
    exact (Metric.closedBall_subset_ball ((lt_div_iff₀ hR).mp hδ₀)).trans hrS

omit [DecidableEq ι] in
private theorem scaled_kernel_support
    (κ : CoordinateVector ι → ℝ) {R δ : ℝ}
    (hbound : tsupport κ ⊆ Metric.closedBall 0 R) (hδ : 0 < δ) :
    tsupport (scaledKernel κ δ) ⊆ Metric.closedBall 0 (δ * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have hn : κ (δ⁻¹ • z) ≠ 0 := by
    change (δ ^ Module.finrank ℝ (CoordinateVector ι))⁻¹ * κ (δ⁻¹ • z) ≠ 0 at hz
    exact (mul_ne_zero_iff.mp hz).2
  have hnorm : ‖δ⁻¹ • z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hbound (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hnorm
  have h := mul_le_mul_of_nonneg_left hnorm hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

/-- Actual positive kernel dilation specializes the genuine localized mollified equation, with every scaled-kernel regularity and support fact derived. -/
theorem localized_scaled_mollified_equation
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S))
    (hw : ∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ z in S, w z * (metricDensity G z * ψ z - divergence (metricFlux G ψ) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) (R δ : ℝ) (hbound : tsupport κ ⊆ Metric.closedBall 0 R)
    (hδ : 0 < δ) (hball : Metric.closedBall x (δ * R) ⊆ S) :
    Integrable (fun z => localizedInput G S hS hG hpos (Metric.closedBall x (δ * R))
      (isCompact_closedBall x (δ * R)) hball w z *
      (metricDensity G z * scaledKernel κ δ (x - z) -
        divergence (metricFlux G (translatedKernel (scaledKernel κ δ) x)) z))
      (Pi.basisFun ℝ ι).addHaar ∧
      (∫ z, localizedInput G S hS hG hpos (Metric.closedBall x (δ * R))
        (isCompact_closedBall x (δ * R)) hball w z *
        (metricDensity G z * scaledKernel κ δ (x - z) -
          divergence (metricFlux G (translatedKernel (scaledKernel κ δ) x)) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0 :=
  localized_mollified_equation G S hS hG hpos w hw (scaledKernel κ δ)
    (scaledKernel_contDiff κ hκ δ) (scaledKernel_hasCompactSupport κ hc hδ)
      x (δ * R) (scaled_kernel_support κ hbound hδ) hball

/-- Haar-L2 right convolution `x ↦ ∫ w(y) κ(x - y) dy` on the coordinate space: the general
`DivergenceMollifierCommutator.mollify` specialized to the Haar measure of `Pi.basisFun`. -/
def mollification (κ : CoordinateVector ι → ℝ) (w : Lp ℝ 2 (Pi.basisFun ℝ ι).addHaar)
    (x : CoordinateVector ι) : ℝ :=
  DivergenceMollifierCommutator.mollify (Pi.basisFun ℝ ι).addHaar κ w x

/-- The actual directional distributional flux after genuine compact-kernel testing. -/
def distributionFlux (G : CoordinateVector ι → Matrix ι ι ℝ) (κ : CoordinateVector ι → ℝ)
    (w : Lp ℝ 2 (Pi.basisFun ℝ ι).addHaar) (x : CoordinateVector ι) : CoordinateVector ι :=
  fun j => ∑ i, weakDirectional (Pi.basisFun ℝ ι).addHaar w (Pi.single i 1)
    (kernelTest (ellipticMatrix G · j i) κ x)

/-- The explicit actual scalar Friedrichs commutators assembled into the matrix remainder. -/
def commutatorRemainder (G : CoordinateVector ι → Matrix ι ι ℝ) (κ : CoordinateVector ι → ℝ)
    (w : Lp ℝ 2 (Pi.basisFun ℝ ι).addHaar) (x : CoordinateVector ι) : CoordinateVector ι :=
  fun j => ∑ i, FriedrichsCommutator.commutator (Pi.basisFun ℝ ι).addHaar (ellipticMatrix G · j i) κ w (Pi.single i 1) x

/-- True compact-kernel differentiation gives the exact mollified flux plus commutator decomposition; no H1 derivative or desired flux callback is assumed. -/
theorem mollified_flux_eq_distribution_add_commutator
    (G : CoordinateVector ι → Matrix ι ι ℝ) (κ : CoordinateVector ι → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (w : Lp ℝ 2 (Pi.basisFun ℝ ι).addHaar) (x : CoordinateVector ι) :
    metricFlux G (mollification κ w) x = distributionFlux G κ w x + commutatorRemainder G κ w x := by
  ext j
  change metricDensity G x * (∑ i, (G x)⁻¹ j i *
      fderiv ℝ (mollification κ w) x (Pi.single i 1)) =
    (∑ i, weakDirectional (Pi.basisFun ℝ ι).addHaar w (Pi.single i 1)
      (kernelTest (ellipticMatrix G · j i) κ x)) +
    ∑ i, FriedrichsCommutator.commutator (Pi.basisFun ℝ ι).addHaar (ellipticMatrix G · j i) κ w (Pi.single i 1) x
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  have hD := mollified_fderiv_apply (Pi.basisFun ℝ ι).addHaar κ hκ hc w x (Pi.single i 1)
  change fderiv ℝ (mollification κ w) x (Pi.single i 1) = _ at hD
  rw [hD]
  unfold FriedrichsCommutator.commutator
  simp only [ellipticMatrix, Matrix.smul_apply, smul_eq_mul]
  ring


private theorem metricDensity_ae_to_haar
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    {f h : CoordinateVector ι → ℝ} (he : f =ᵐ[metricCoordinateMeasure G S] h) :
    f =ᵐ[(Pi.basisFun ℝ ι).addHaar.restrict S] h := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (metricDensity G z))
      ((Pi.basisFun ℝ ι).addHaar.restrict S) :=
    (((sqrt_det_contDiffOn G S hG hpos).continuousOn).aemeasurable hS.measurableSet).ennreal_ofReal
  have hh := (ae_withDensity_iff' hm).mp he
  filter_upwards [hh, ae_restrict_mem hS.measurableSet] with z hz hzs
  exact hz (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hpos z hzs).det_pos))

section ActualChart
open NumStability.Geometry.Manifold
open BasisChartCoordinates BasisChartDifferentialTransport RiemannianVolumeGluing
open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine actual chart-density L2 class, constructed from the original normalized-volume L2 representative. -/
def chartInput (a : M) (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    Lp ℝ 2 (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) :=
  (coordinateRepresentative_memLp g e a w).toLp (fun z => w (basisInverseChart e a z))

set_option backward.isDefEq.respectTransparency false in
/-- The actual global shifted annihilator supplies every weak-equation and chart-input premise of the positive-scale mollified identity; no PDE or local L2 callback remains. -/
theorem actual_chart_scaled_mollified_equation (a : M)
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) (R δ : ℝ) (hbound : tsupport κ ⊆ Metric.closedBall 0 R)
    (hδ : 0 < δ) (hball : Metric.closedBall x (δ * R) ⊆ basisChartTarget e a) :
    let G := basisCoordinateMetric g e a
    let S := basisChartTarget e a
    let u := localizedInput G S (basisChartTarget_isOpen e a)
      (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a)
      (Metric.closedBall x (δ * R)) (isCompact_closedBall x (δ * R)) hball (chartInput g e a w)
    Integrable (fun z => u z * (metricDensity G z * scaledKernel κ δ (x - z) -
      divergence (metricFlux G (translatedKernel (scaledKernel κ δ) x)) z))
      (Pi.basisFun ℝ ι).addHaar ∧
      (∫ z, u z * (metricDensity G z * scaledKernel κ δ (x - z) -
        divergence (metricFlux G (translatedKernel (scaledKernel κ δ) x)) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0 := by
  have hEq : (chartInput g e a w : CoordinateVector ι → ℝ) =ᵐ[
      (Pi.basisFun ℝ ι).addHaar.restrict (basisChartTarget e a)]
      fun z => w (basisInverseChart e a z) :=
    metricDensity_ae_to_haar (basisCoordinateMetric g e a) (basisChartTarget e a)
      (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
      (basisCoordinateMetric_posDef g e a) (coordinateRepresentative_memLp g e a w).coeFn_toLp
  apply localized_scaled_mollified_equation (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) (chartInput g e a w) _ κ hκ hc x R δ hbound hδ hball
  intro ψ hψ hcomp hsub
  have hz := (annihilator_chart_test_equation g e a w hw ψ hψ hcomp hsub).2
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [hEq] with z he
  rw [he]

end ActualChart

end NumStability.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification

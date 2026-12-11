import ComputationalMathematics.Geometry.Manifold.RiemannianGraphChartFluxEquation
import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification
import Mathlib.MeasureTheory.Function.Holder
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyDivergenceMollification
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutoff source equation for the closed Laplacian graph in a chart

Let `(u, z)` lie in the closed graph of the metric Laplacian on the normalized L2 space of a
Riemannian manifold, and fix a basis chart with coordinate Gram matrix `G`, density
`ρ = √(det G)` and the Haar measure on the coordinate space. Write `W` and `Vⱼ` for the chart
readouts of `u` and of its coordinate weak derivatives, taken from the energy lift of `(u, z)`.
For a smooth cutoff `χ` compactly supported in the chart:

* the chart representative `z ∘ φ⁻¹` (with `φ⁻¹` the inverse chart) has a compactly supported
  Haar-L2 zero extension, and `χ ρ (z ∘ φ⁻¹)` is Haar-L2;
* the cutoff source `χ ρ (z ∘ φ⁻¹) + 2 ∑ᵢⱼ (ρ G⁻¹)ᵢⱼ ∂ᵢχ Vⱼ + div(ρ G⁻¹ ∇χ) W` is Haar-L2;
* integration by parts against compactly supported metric fluxes gives the first-order and the
  second-order (divergence-form) weak equations for the cutoff function `χ (u ∘ φ⁻¹)` with this
  source, for every compactly supported smooth test function;
* the cutoff extensions of the coefficients `ρ G⁻¹` are smooth, compactly supported and
  symmetric, and agree with the chart coefficients near the cutoff support; every compact
  subset of the chart has a smooth `[0, 1]`-valued cutoff equal to one near it;
* consequently the distributional flux of the cutoff weak derivatives has an L2 source, and
  mollification by a fixed smooth, compactly supported, nonnegative kernel of unit mass gives a
  local graph approximation of the cutoff function.

Every model dimension, including zero, is covered; no orientability or connectedness is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianGraphCutoffSource

open BasisChartCoordinates BasisChartDifferentialTransport RiemannianChartWeakEquation
open RiemannianGraphChartTestEquation RiemannianGraphChartFluxEquation
open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianLaplacianL2 RiemannianVolumeGluing RiemannianSmoothL2Core
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

private theorem density_cutoff_regular (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a) :
    ContDiff ℝ ∞ (fun q => χ q * metricDensity (basisCoordinateMetric g e a) q) ∧
      HasCompactSupport (fun q => χ q * metricDensity (basisCoordinateMetric g e a) q) := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hρ : ContDiffOn ℝ ∞ (metricDensity G) S :=
    sqrt_det_contDiffOn G S (basisCoordinateMetric_contDiffOn g e a)
      (basisCoordinateMetric_posDef g e a)
  have hsub : tsupport (fun q => χ q * metricDensity G q) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  refine ⟨?_, hcχ.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport χ
  · exact (hχ.contDiffOn.mul hρ).contDiffAt (hS.mem_nhds (hsχ hq))
  · have hn : q ∉ tsupport (fun y => χ y * metricDensity G y) := fun h => hq (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem cutoff_flux_support (a : M) (χ : (Fin n → ℝ) → ℝ) :
    tsupport (metricFlux (basisCoordinateMetric g e a) χ) ⊆ tsupport χ :=
  (tsupport_smul_subset_right (metricDensity (basisCoordinateMetric g e a))
    (metricGradient (basisCoordinateMetric g e a) χ)).trans
      (metricGradient_tsupport_subset (basisCoordinateMetric g e a) χ)

private theorem cutoff_flux_regular (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a) :
    ContDiff ℝ ∞ (metricFlux (basisCoordinateMetric g e a) χ) ∧
      HasCompactSupport (metricFlux (basisCoordinateMetric g e a) χ) := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hp : ∀ q ∈ S, (G q).PosDef := basisCoordinateMetric_posDef g e a
  have hl : ContDiffOn ℝ ∞ (metricFlux G χ) S :=
    (sqrt_det_contDiffOn G S hG hp).smul
      (metricGradient_contDiffOn G χ S hS hG hχ.contDiffOn hp)
  have hs := cutoff_flux_support g e a χ
  refine ⟨?_, hcχ.of_isClosed_subset (isClosed_tsupport _) hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport χ
  · exact hl.contDiffAt (hS.mem_nhds (hsχ hq))
  · have hn : q ∉ tsupport (metricFlux G χ) := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem divergence_support_subset (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    tsupport (divergence F) ⊆ tsupport F := by
  apply closure_minimal _ (isClosed_tsupport F)
  intro q hq
  by_contra hn
  have hd : fderiv ℝ F q = 0 := fderiv_of_notMem_tsupport ℝ hn
  exact hq (by
    rw [divergence_eq_sum]
    simp only [hd, zero_apply, Pi.zero_apply, Finset.sum_const_zero])

private theorem divergence_continuous
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiff ℝ ∞ F) :
    Continuous (divergence F) := by
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hc : Continuous (fun q => ∑ i, fderiv ℝ F q (Pi.single i 1) i) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).comp (hD.clm_apply continuous_const)
  exact hc.congr (fun q => (divergence_eq_sum F q).symm)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [T2Space M] in
/-- Raw inverse-chart values of the same original Lp representative have a
Haar-L2 compact zero extension. The actual density lower bound and restricted
measurability are derived; no coordinate L2 or measure-equivalence premise. -/
theorem compact_inverse_chart_memLp (a : M) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hKS : K ⊆ basisChartTarget e a)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    MemLp (K.indicator (fun q => w (basisInverseChart e a q))) 2
      (Pi.basisFun ℝ (Fin n)).addHaar := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  let f : (Fin n → ℝ) → ℝ := fun q => w (basisInverseChart e a q)
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hp : ∀ q ∈ S, (G q).PosDef := basisCoordinateMetric_posDef g e a
  have hmem : MemLp f 2 (metricCoordinateMeasure G S) :=
    coordinateRepresentative_memLp g e a w
  have hinv : ContinuousOn (basisInverseChart e a) K :=
    (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn
      (fun q hq => hKS hq)
  have hm : AEMeasurable f (μ.restrict K) :=
    (Lp.stronglyMeasurable w).measurable.comp_aemeasurable
      (hinv.aemeasurable hK.measurableSet)
  have hstrong : AEStronglyMeasurable f (μ.restrict K) := hm.aestronglyMeasurable
  have hρ := (sqrt_det_contDiffOn G S hG hp).continuousOn
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le' (hρ.mono hKS)
    (fun q hq => Real.sqrt_pos.mpr (hp q (hKS hq)).det_pos)
  have hI : IntegrableOn (fun q => metricDensity G q * f q ^ 2) S μ :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ (Fin n)) S hS
      (metricDensity G) _ hρ (fun q hq => (Real.sqrt_pos.mpr (hp q hq).det_pos).le)).mp
        hmem.integrable_sq
  have hIK := hI.mono_set hKS
  have hsq : IntegrableOn (fun q => f q ^ 2) K μ := by
    apply (hIK.const_mul c⁻¹).mono' (hstrong.pow 2)
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    change |f q ^ 2| ≤ c⁻¹ * (metricDensity G q * f q ^ 2)
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hmin q hq) (sq_nonneg (f q))) (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
    ((memLp_two_iff_integrable_sq hstrong).mpr hsq)

private theorem compact_coefficient_mul_memLp
    (w : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) (c : (Fin n → ℝ) → ℝ)
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    MemLp (fun q => c q * w q) 2 (Pi.basisFun ℝ (Fin n)).addHaar := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcc
  have htop : MemLp c ∞ (Pi.basisFun ℝ (Fin n)).addHaar :=
    memLp_top_of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)
  simpa only [smul_eq_mul] using! htop.smul (r := 2) (Lp.memLp w)

omit [T2Space M] in
/-- Literal compact density times the same raw original source is Haar-L2.
The chosen Haar representative used inside the proof does not alter the result's
raw formula; its AE substitution is multiplied by the actual compact cutoff. -/
theorem cutoff_density_source_memLp (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (z : Lp ℝ 2 (normalizedChartVolume g e)) :
    MemLp (fun q => χ q * metricDensity (basisCoordinateMetric g e a) q *
      z (basisInverseChart e a q)) 2 (Pi.basisFun ℝ (Fin n)).addHaar := by
  let f : (Fin n → ℝ) → ℝ := fun q => z (basisInverseChart e a q)
  have hm := compact_inverse_chart_memLp g e a (tsupport χ) hcχ hsχ z
  let Q := hm.toLp ((tsupport χ).indicator f)
  have hQ : (Q : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      (tsupport χ).indicator f := hm.coeFn_toLp
  have hr := density_cutoff_regular g e a χ hχ hcχ hsχ
  have hp := compact_coefficient_mul_memLp Q
    (fun q => χ q * metricDensity (basisCoordinateMetric g e a) q) hr.1.continuous hr.2
  apply (memLp_congr_ae ?_).mp hp
  filter_upwards [hQ] with q hq
  rw [hq]
  by_cases hqχ : q ∈ tsupport χ
  · rw [Set.indicator_of_mem hqχ]
  · have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport hqχ
    simp only [hz, zero_mul]

/-- The literal RHS formula, with the actual inverse metric and density.
This definition supplies no PDE or integrability premise. -/
def cutoffRhsRaw (a : M) (χ : (Fin n → ℝ) → ℝ)
    (z : Lp ℝ 2 (normalizedChartVolume g e))
    (W : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar)
    (V : Fin n → Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) (q : Fin n → ℝ) : ℝ :=
  χ q * metricDensity (basisCoordinateMetric g e a) q * z (basisInverseChart e a q) +
    2 * (∑ j, ∑ i, fluxTestCoefficient g e a χ i j q * V j q) +
    divergence (metricFlux (basisCoordinateMetric g e a) χ) q * W q

omit [T2Space M] in
private theorem cutoffRhsRaw_memLp (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (z : Lp ℝ 2 (normalizedChartVolume g e))
    (W : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar)
    (V : Fin n → Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    MemLp (cutoffRhsRaw g e a χ z W V) 2 (Pi.basisFun ℝ (Fin n)).addHaar := by
  have hcoeff (j i : Fin n) : MemLp
      (fun q => fluxTestCoefficient g e a χ i j q * V j q) 2
      (Pi.basisFun ℝ (Fin n)).addHaar := by
    have hr := chart_flux_coefficients_regular g e a χ hχ hcχ hsχ i j
    exact compact_coefficient_mul_memLp (V j) _ hr.1.continuous hr.2.1
  have hsum : MemLp (fun q => ∑ j, ∑ i, fluxTestCoefficient g e a χ i j q * V j q) 2
      (Pi.basisFun ℝ (Fin n)).addHaar := by
    exact memLp_finsetSum Finset.univ (fun j _ =>
      memLp_finsetSum Finset.univ (fun i _ => hcoeff j i))
  have hflux := cutoff_flux_regular g e a χ hχ hcχ hsχ
  have hdiv : HasCompactSupport (divergence (metricFlux (basisCoordinateMetric g e a) χ)) :=
    hflux.2.of_isClosed_subset (isClosed_tsupport _) (divergence_support_subset _)
  have hzero := compact_coefficient_mul_memLp W _
    (divergence_continuous _ hflux.1) hdiv
  have htwo : MemLp (fun q => 2 * (∑ j, ∑ i,
      fluxTestCoefficient g e a χ i j q * V j q)) 2
      (Pi.basisFun ℝ (Fin n)).addHaar := by
    simpa only [smul_eq_mul] using! hsum.const_smul (2 : ℝ)
  exact ((cutoff_density_source_memLp g e a χ hχ hcχ hsχ z).add htwo).add hzero

/-- An actual Haar-L2 class of the whole literal cutoff RHS for the SAME graph
pair and actual readouts. This is the source-class construction only: no cutoff
weak equation, bounded graph approximation or nonlinear chain claim is made. -/
theorem graph_cutoff_source_data
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a) :
    let U := graphEnergyLift g e u z
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    ∃ F : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar,
      (F : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
        cutoffRhsRaw g e a χ z W V ∧ energyInclusion g e U = u := by
  let U : energyHilbert g e := graphEnergyLift g e u z
  let W := readout g e a θ hθ hcθ hsθ none U
  let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  have hmem := cutoffRhsRaw_memLp g e a χ hχ hcχ hsχ z W V
  exact ⟨hmem.toLp (cutoffRhsRaw g e a χ z W V), hmem.coeFn_toLp,
    (graphEnergyLift_data g e u z hgraph).1⟩

private theorem haar_test_product_integrable
    (w : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun q => w q * f q) (Pi.basisFun ℝ (Fin n)).addHaar := by
  simpa only [smul_eq_mul, mul_comm] using
    ((Lp.memLp w).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hf hcf

/-- Genuine product IBP with actual compact metric flux components and actual
completed-energy readouts. Both integrals are proved integrable. The arbitrary
global compact smooth test need not be supported in the chart; actual flux zero
germs localize its product. This does not assume or assert the full cutoff PDE. -/
theorem cutoff_flux_product_ibp
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (U : energyHilbert g e)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (_hcψ : HasCompactSupport ψ)
    (j : Fin n) :
    let F := metricFlux (basisCoordinateMetric g e a) χ
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := readout g e a θ hθ hcθ hsθ (some j) U
    Integrable (fun q => W q *
      (F q j * fderiv ℝ ψ q (Pi.single j 1) +
        ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1)))
      (Pi.basisFun ℝ (Fin n)).addHaar ∧
    Integrable (fun q => V q * (F q j * ψ q)) (Pi.basisFun ℝ (Fin n)).addHaar ∧
    (∫ q, W q * (F q j * fderiv ℝ ψ q (Pi.single j 1) +
        ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1))
        ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
      -(∫ q, V q * (F q j * ψ q) ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let F := metricFlux (basisCoordinateMetric g e a) χ
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ (some j) U
  have hF := cutoff_flux_regular g e a χ hχ hcχ hsχ
  have hFj : ContDiff ℝ ∞ (fun q => F q j) := contDiff_pi.mp hF.1 j
  have hsub : tsupport (fun q => F q j) ⊆ tsupport F := by
    apply closure_minimal _ (isClosed_tsupport F)
    intro q hq
    by_contra hn
    exact hq (congrArg (fun v : Fin n → ℝ => v j) (image_eq_zero_of_notMem_tsupport hn))
  have hFc : HasCompactSupport (fun q => F q j) :=
    hF.2.of_isClosed_subset (isClosed_tsupport _) hsub
  let t : (Fin n → ℝ) → ℝ := fun q => F q j * ψ q
  have ht : ContDiff ℝ ∞ t := hFj.mul hψ
  have hct : HasCompactSupport t := hFc.mul_right
  have hder (q : Fin n → ℝ) : fderiv ℝ t q (Pi.single j 1) =
      F q j * fderiv ℝ ψ q (Pi.single j 1) +
        ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1) := by
    change fderiv ℝ (fun y => F y j * ψ y) q (Pi.single j 1) = _
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1))
      (fderiv_fun_mul ((hFj.differentiable (by simp)) q)
        ((hψ.differentiable (by simp)) q))
  have hIW : Integrable (fun q => W q * fderiv ℝ t q (Pi.single j 1)) μ :=
    haar_test_product_integrable W _
      ((ht.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hct.fderiv_apply ℝ (Pi.single j 1))
  have hIV : Integrable (fun q => V q * t q) μ :=
    haar_test_product_integrable V t ht.continuous hct
  have hIBP := readout_weak_derivative g e a θ hθ hcθ hsθ j U t ht hct
  refine ⟨?_, hIV, ?_⟩
  · simpa only [hder] using hIW
  · simpa only [hder] using hIBP

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_flux_row (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a) (j : Fin n) (q : Fin n → ℝ) :
    metricFlux (basisCoordinateMetric g e a) χ q j =
      ∑ i, fluxTestCoefficient g e a χ i j q := by
  let G := basisCoordinateMetric g e a
  by_cases hq : q ∈ basisChartTarget e a
  · have hsym : (G q).IsSymm := by
      change (G q).transpose = G q
      have h := (basisCoordinateMetric_posDef g e a q hq).isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [metricFlux_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => (metricDensity G q * t) *
      fderiv ℝ χ q (Pi.single i 1)) (hsym.inv.apply i j)
  · have hn : q ∉ tsupport χ := fun h => hq (hsχ h)
    have hD : fderiv ℝ χ q = 0 := fderiv_of_notMem_tsupport ℝ hn
    simp only [metricFlux_apply, fluxTestCoefficient, hD,
      zero_apply, mul_zero, Finset.sum_const_zero]

private theorem cutoff_divergence_sum
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiff ℝ ∞ F)
    (q : Fin n → ℝ) :
    divergence F q = ∑ j, fderiv ℝ (fun y => F y j) q (Pi.single j 1) := by
  rw [divergence_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  let ev : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hd := (ev.hasFDerivAt (x := F q)).comp q
    ((hF.differentiable (by simp)) q).hasFDerivAt
  exact (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hd.fderiv).symm

/-- The actual first-order cutoff equation with the full literal L2 source.
The two left terms are the weak flux of the actual product chi*W, expanded by
its proved weak derivative. Every integral is genuinely integrable; arbitrary
global compact smooth tests are allowed. No PDE, source-class or coordinate
regularity conclusion is supplied as a premise. -/
theorem graph_cutoff_first_order_equation
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (hθone : ∀ q ∈ tsupport χ, θ q = 1)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let G := basisCoordinateMetric g e a
    let U := graphEnergyLift g e u z
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    let P := fun q => ∑ j, ∑ i, χ q * (metricDensity G q * (G q)⁻¹ i j) *
      V j q * fderiv ℝ ψ q (Pi.single i 1)
    let Q := fun q => ∑ j, W q *
      (metricFlux G χ q j * fderiv ℝ ψ q (Pi.single j 1))
    Integrable P μ ∧ Integrable Q μ ∧
      Integrable (fun q => cutoffRhsRaw g e a χ z W V q * ψ q) μ ∧
      -(∫ q, P q ∂μ) - (∫ q, Q q ∂μ) =
        ∫ q, cutoffRhsRaw g e a χ z W V q * ψ q ∂μ := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let G := basisCoordinateMetric g e a
  let U : energyHilbert g e := graphEnergyLift g e u z
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Fin n → Lp ℝ 2 μ := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  let F := metricFlux G χ
  let t : (Fin n → ℝ) → ℝ := fun q => χ q * ψ q
  let C : (Fin n → ℝ) → ℝ := fun q => ∑ j, ∑ i,
    fluxTestCoefficient g e a χ i j q * V j q * ψ q
  let P : (Fin n → ℝ) → ℝ := fun q => ∑ j, ∑ i,
    χ q * (metricDensity G q * (G q)⁻¹ i j) * V j q *
      fderiv ℝ ψ q (Pi.single i 1)
  let Q : (Fin n → ℝ) → ℝ := fun q => ∑ j,
    W q * (F q j * fderiv ℝ ψ q (Pi.single j 1))
  let D : (Fin n → ℝ) → ℝ := fun q => W q * divergence F q * ψ q
  let Z : (Fin n → ℝ) → ℝ := fun q => χ q * metricDensity G q *
    z (basisInverseChart e a q) * ψ q
  have ht : ContDiff ℝ ∞ t := hχ.mul hψ
  have hct : HasCompactSupport t := hcχ.mul_right
  have hst : tsupport t ⊆ basisChartTarget e a :=
    tsupport_mul_subset_left.trans hsχ
  have hd (q : Fin n → ℝ) (i : Fin n) :
      fderiv ℝ t q (Pi.single i 1) =
        χ q * fderiv ℝ ψ q (Pi.single i 1) +
          ψ q * fderiv ℝ χ q (Pi.single i 1) := by
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      (fderiv_fun_mul ((hχ.differentiable (by simp)) q)
        ((hψ.differentiable (by simp)) q))
  have hCij (i j : Fin n) : Integrable (fun q =>
      fluxTestCoefficient g e a χ i j q * V j q * ψ q) μ := by
    have hr := chart_flux_coefficients_regular g e a χ hχ hcχ hsχ i j
    exact (haar_test_product_integrable (V j) _ (hr.1.continuous.mul hψ.continuous)
      (hr.2.1.mul_right)).congr (Eventually.of_forall (fun q => by
        simp only [Pi.mul_apply]; ring))
  have hTij (i j : Fin n) : Integrable (fun q =>
      (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ t q (Pi.single i 1)) μ := by
    have hr := chart_flux_coefficients_regular g e a t ht hct hst i j
    exact (haar_test_product_integrable (V j) _ hr.1.continuous hr.2.1).congr
      (Eventually.of_forall (fun q => by unfold fluxTestCoefficient; ring))
  have hPij (i j : Fin n) : Integrable (fun q =>
      χ q * (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ ψ q (Pi.single i 1)) μ := by
    exact ((hTij i j).sub (hCij i j)).congr (Eventually.of_forall (fun q => by
      change (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ t q (Pi.single i 1) - _ = _
      rw [hd q i]
      unfold fluxTestCoefficient
      ring))
  have hC : Integrable C μ := integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun i _ => hCij i j))
  have hP : Integrable P μ := integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun i _ => hPij i j))
  have hF := cutoff_flux_regular g e a χ hχ hcχ hsχ
  have hQj (j : Fin n) : Integrable (fun q => W q *
      (F q j * fderiv ℝ ψ q (Pi.single j 1))) μ := by
    have hFj : ContDiff ℝ ∞ (fun q => F q j) := contDiff_pi.mp hF.1 j
    have hs : tsupport (fun q => F q j) ⊆ tsupport F := by
      apply closure_minimal _ (isClosed_tsupport F)
      intro q hq
      by_contra hn
      exact hq (congrArg (fun v : Fin n → ℝ => v j) (image_eq_zero_of_notMem_tsupport hn))
    have hFjc : HasCompactSupport (fun q => F q j) :=
      hF.2.of_isClosed_subset (isClosed_tsupport _) hs
    exact haar_test_product_integrable W _
      (hFj.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
      hFjc.mul_right
  have hQ : Integrable Q μ := integrable_finsetSum _ (fun j _ => hQj j)
  have hD : Integrable D μ := by
    have hcdiv : HasCompactSupport (divergence F) :=
      hF.2.of_isClosed_subset (isClosed_tsupport _) (divergence_support_subset F)
    exact (haar_test_product_integrable W _
      ((divergence_continuous F hF.1).mul hψ.continuous) hcdiv.mul_right).congr
        (Eventually.of_forall (fun q => by dsimp only [Pi.mul_apply, D]; ring))
  have hZ : Integrable Z μ := by
    have hm := cutoff_density_source_memLp g e a χ hχ hcχ hsχ z
    exact ((hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hcψ).congr (Eventually.of_forall (fun q => by
        simp only [smul_eq_mul]; ring))
  have hgraphTest := graph_chart_first_order_equation g e u z hgraph
    a θ hθ hcθ hsθ t ht hct hst
      (fun q hq => hθone q (tsupport_mul_subset_left hq))
  have hfirst : -(∫ q, P q ∂μ) - (∫ q, C q ∂μ) = ∫ q, Z q ∂μ := by
    have hleft : (∑ j, ∑ i, ∫ q, (metricDensity G q * (G q)⁻¹ i j) * V j q *
        fderiv ℝ t q (Pi.single i 1) ∂μ) = (∫ q, P q ∂μ) + (∫ q, C q ∂μ) := by
      rw [← integral_add hP hC]
      rw [show (fun q => P q + C q) = (fun q => ∑ j, ∑ i,
          (metricDensity G q * (G q)⁻¹ i j) * V j q *
            fderiv ℝ t q (Pi.single i 1)) from by
        funext q
        simp only [P, C, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hd q i]
        unfold fluxTestCoefficient
        ring]
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun i _ => hTij i j))]
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_finsetSum _ (fun i _ => hTij i j)).symm
    have hright : (∫ q in basisChartTarget e a, z (basisInverseChart e a q) *
        (metricDensity G q * t q) ∂μ) = ∫ q, Z q ∂μ := by
      calc
        _ = ∫ q in basisChartTarget e a, Z q ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun q => by dsimp [Z, t]; ring)
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
          have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hsχ h))
          simp only [Z, hz, zero_mul])
    have heq := hgraphTest.2
    change -(∑ j, ∑ i, ∫ q, (metricDensity G q * (G q)⁻¹ i j) * V j q *
      fderiv ℝ t q (Pi.single i 1) ∂μ) = _ at heq
    rw [hleft, hright] at heq
    linarith
  have hcross : (∫ q, Q q ∂μ) + (∫ q, D q ∂μ) = -(∫ q, C q ∂μ) := by
    have heach (j : Fin n) := cutoff_flux_product_ibp g e a θ hθ hcθ hsθ U
      χ hχ hcχ hsχ ψ hψ hcψ j
    have hsum := congrArg (fun v : Fin n → ℝ => ∑ j, v j)
      (funext (fun j => (heach j).2.2))
    have hWsum : (∑ j, ∫ q, W q * (F q j * fderiv ℝ ψ q (Pi.single j 1) +
        ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1)) ∂μ) =
        (∫ q, Q q ∂μ) + (∫ q, D q ∂μ) := by
      rw [← integral_add hQ hD]
      rw [show (fun q => Q q + D q) = (fun q => ∑ j, W q *
          (F q j * fderiv ℝ ψ q (Pi.single j 1) +
            ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1))) from by
        funext q
        dsimp only [Q, D]
        rw [cutoff_divergence_sum F hF.1 q, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring]
      exact (integral_finsetSum _ (fun j _ => (heach j).1)).symm
    have hVsum : (∑ j, ∫ q, V j q * (F q j * ψ q) ∂μ) = ∫ q, C q ∂μ := by
      rw [show C = (fun q => ∑ j, ∑ i, V j q *
          (fluxTestCoefficient g e a χ i j q * ψ q)) from by
        funext q
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ =>
        (hCij i j).congr (Eventually.of_forall (fun q => by ring))))]
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        change V j q * (metricFlux (basisCoordinateMetric g e a) χ q j * ψ q) =
          ∑ i, V j q * (fluxTestCoefficient g e a χ i j q * ψ q)
        rw [cutoff_flux_row g e a χ hsχ j q, Finset.sum_mul, Finset.mul_sum])
    change (∑ j, ∫ q, W q * (F q j * fderiv ℝ ψ q (Pi.single j 1) +
      ψ q * fderiv ℝ (fun y => F y j) q (Pi.single j 1)) ∂μ) =
      ∑ j, -(∫ q, V j q * (F q j * ψ q) ∂μ) at hsum
    rw [hWsum, Finset.sum_neg_distrib, hVsum] at hsum
    exact hsum
  have hraw (q : Fin n → ℝ) : cutoffRhsRaw g e a χ z W V q * ψ q =
      Z q + (2 * C q + D q) := by
    dsimp only [cutoffRhsRaw, Z, C, D, F]
    simp only [← Finset.sum_mul]
    ring
  have hrawI : Integrable (fun q => cutoffRhsRaw g e a χ z W V q * ψ q) μ := by
    exact (hZ.add ((hC.const_mul 2).add hD)).congr
      (Eventually.of_forall (fun q => (hraw q).symm))
  refine ⟨hP, hQ, hrawI, ?_⟩
  have hfinal : (∫ q, cutoffRhsRaw g e a χ z W V q * ψ q ∂μ) =
      (∫ q, Z q ∂μ) + (2 * (∫ q, C q ∂μ) + (∫ q, D q ∂μ)) := by
    simp_rw [hraw]
    have h2 : Integrable (fun q => 2 * C q) μ := hC.const_mul 2
    have h2D : Integrable (fun q => 2 * C q + D q) μ := h2.add hD
    rw [integral_add hZ h2D, integral_add h2 hD, integral_const_mul]
  rw [hfinal]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem localized_test_flux_regular (a : M) (χ ψ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ basisChartTarget e a) (hψ : ContDiff ℝ ∞ ψ) :
    let L := fun q => χ q • metricFlux (basisCoordinateMetric g e a) ψ q
    ContDiff ℝ ∞ L ∧ HasCompactSupport L ∧ tsupport L ⊆ tsupport χ := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  let L := fun q => χ q • metricFlux G ψ q
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hp : ∀ q ∈ S, (G q).PosDef := basisCoordinateMetric_posDef g e a
  have hF : ContDiffOn ℝ ∞ (metricFlux G ψ) S :=
    (sqrt_det_contDiffOn G S hG hp).smul
      (metricGradient_contDiffOn G ψ S hS hG hψ.contDiffOn hp)
  have hs : tsupport L ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro q hq
    by_contra hn
    exact hq (by simp only [L, image_eq_zero_of_notMem_tsupport hn, zero_smul])
  refine ⟨?_, hcχ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport χ
  · exact (hχ.contDiffOn.smul hF).contDiffAt (hS.mem_nhds (hsχ hq))
  · have hn : q ∉ tsupport L := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem readout_compact_flux_ibp
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (L : (Fin n → ℝ) → (Fin n → ℝ))
    (hL : ContDiff ℝ ∞ L) (hcL : HasCompactSupport L) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    Integrable (fun q => W q * divergence L q) μ ∧
      Integrable (fun q => ∑ j, V j q * L q j) μ ∧
      (∫ q, W q * divergence L q ∂μ) = -(∫ q, ∑ j, V j q * L q j ∂μ) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Fin n → Lp ℝ 2 μ := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  have hj (j : Fin n) : ContDiff ℝ ∞ (fun q => L q j) := contDiff_pi.mp hL j
  have hcj (j : Fin n) : HasCompactSupport (fun q => L q j) := by
    apply hcL.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport L)
    intro q hq
    by_contra hn
    exact hq (congrArg (fun v : Fin n → ℝ => v j) (image_eq_zero_of_notMem_tsupport hn))
  have hIW (j : Fin n) : Integrable (fun q =>
      W q * fderiv ℝ (fun y => L y j) q (Pi.single j 1)) μ :=
    haar_test_product_integrable W _
      (((hj j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hcj j).fderiv_apply ℝ (Pi.single j 1))
  have hIV (j : Fin n) : Integrable (fun q => V j q * L q j) μ :=
    haar_test_product_integrable (V j) _ (hj j).continuous (hcj j)
  have he (q : Fin n → ℝ) : W q * divergence L q =
      ∑ j, W q * fderiv ℝ (fun y => L y j) q (Pi.single j 1) := by
    rw [cutoff_divergence_sum L hL q, Finset.mul_sum]
  have hleft : Integrable (fun q => W q * divergence L q) μ :=
    (integrable_finsetSum _ (fun j _ => hIW j)).congr
      (Eventually.of_forall (fun q => (he q).symm))
  refine ⟨hleft, integrable_finsetSum _ (fun j _ => hIV j), ?_⟩
  change (∫ q, W q * divergence L q ∂μ) = -(∫ q, ∑ j, V j q * L q j ∂μ)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hIW j),
    integral_finsetSum _ (fun j _ => hIV j)]
  have hibp (j : Fin n) :
      (∫ q, W q * fderiv ℝ (fun y => L y j) q (Pi.single j 1) ∂μ) =
        -(∫ q, V j q * L q j ∂μ) :=
    readout_weak_derivative g e a θ hθ hcθ hsθ j U
      (fun q => L q j) (hj j) (hcj j)
  simp_rw [hibp]
  simp only [Finset.sum_neg_distrib]

/-- The full actual second-order cutoff equation for the SAME original graph
function. No global metric extension, coordinate H1/H2 regularity or weak PDE is
assumed. Actual cutoff flux tests and energy readout IBP prove integrability and
the equality for every global compact smooth test, including dimension zero. -/
theorem graph_cutoff_weak_equation
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (hθone : ∀ q ∈ tsupport χ, θ q = 1)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let G := basisCoordinateMetric g e a
    let U := graphEnergyLift g e u z
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    Integrable (fun q => χ q * u (basisInverseChart e a q) *
        divergence (metricFlux G ψ) q) μ ∧
      Integrable (fun q => cutoffRhsRaw g e a χ z W V q * ψ q) μ ∧
      (∫ q, χ q * u (basisInverseChart e a q) * divergence (metricFlux G ψ) q ∂μ) =
        ∫ q, cutoffRhsRaw g e a χ z W V q * ψ q ∂μ := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let G := basisCoordinateMetric g e a
  let U : energyHilbert g e := graphEnergyLift g e u z
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Fin n → Lp ℝ 2 μ := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  let F := metricFlux G ψ
  let H := metricFlux G χ
  let L : (Fin n → ℝ) → (Fin n → ℝ) := fun q => χ q • F q
  let P : (Fin n → ℝ) → ℝ := fun q => ∑ j, ∑ i,
    χ q * (metricDensity G q * (G q)⁻¹ i j) * V j q *
      fderiv ℝ ψ q (Pi.single i 1)
  let Q : (Fin n → ℝ) → ℝ := fun q => ∑ j,
    W q * (H q j * fderiv ℝ ψ q (Pi.single j 1))
  have hS : IsOpen (basisChartTarget e a) := basisChartTarget_isOpen e a
  have hp := basisCoordinateMetric_posDef g e a
  have hG := basisCoordinateMetric_contDiffOn g e a
  have hF : ContDiffOn ℝ ∞ F (basisChartTarget e a) :=
    (sqrt_det_contDiffOn G _ hG hp).smul
      (metricGradient_contDiffOn G ψ _ hS hG hψ.contDiffOn hp)
  have hL := localized_test_flux_regular g e a χ ψ hχ hcχ hsχ hψ
  have hIBP := readout_compact_flux_ibp g e a θ hθ hcθ hsθ U L hL.1 hL.2.1
  have hfirst := graph_cutoff_first_order_equation g e u z hgraph
    a θ hθ hcθ hsθ χ hχ hcχ hsχ hθone ψ hψ hcψ
  have hrow (q : Fin n → ℝ) (j : Fin n) :
      χ q * F q j = ∑ i, χ q * (metricDensity G q * (G q)⁻¹ i j) *
        fderiv ℝ ψ q (Pi.single i 1) := by
    by_cases hq : q ∈ basisChartTarget e a
    · have hsym : (G q).IsSymm := by
        change (G q).transpose = G q
        have h := (hp q hq).isHermitian.eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [show F q j = ∑ i, (metricDensity G q * (G q)⁻¹ j i) *
          fderiv ℝ ψ q (Pi.single i 1) from metricFlux_apply G ψ q j,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym.inv.apply i j]
      ring
    · have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hsχ h))
      simp only [hz, zero_mul, Finset.sum_const_zero]
  have hVP (q : Fin n → ℝ) : (∑ j, V j q * L q j) = P q := by
    apply Finset.sum_congr rfl
    intro j _
    change V j q * (χ q * F q j) = _
    rw [hrow q j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsympair (q : Fin n → ℝ) : fderiv ℝ χ q (F q) = fderiv ℝ ψ q (H q) := by
    by_cases hq : q ∈ basisChartTarget e a
    · have hpair := metricGradient_pairing G χ q (metricGradient G ψ q) (hp q hq)
      rw [metricGradient_metric_image G ψ q (hp q hq), dotProduct_comm,
        differentialCoordinates_pairing] at hpair
      change fderiv ℝ χ q (metricDensity G q • metricGradient G ψ q) =
        fderiv ℝ ψ q (metricDensity G q • metricGradient G χ q)
      simp only [map_smul, smul_eq_mul]
      rw [hpair]
    · have hn : q ∉ tsupport χ := fun h => hq (hsχ h)
      have hχzero : fderiv ℝ χ q = 0 := fderiv_of_notMem_tsupport ℝ hn
      have hHzero : H q = 0 := by
        change metricFlux G χ q = 0
        have hczero : differentialCoordinates χ q = 0 := by
          ext i
          exact congrArg (fun J : (Fin n → ℝ) →L[ℝ] ℝ => J (Pi.single i 1)) hχzero
        change metricDensity G q • ((G q)⁻¹ *ᵥ differentialCoordinates χ q) = 0
        rw [hczero, Matrix.mulVec_zero, smul_zero]
      simp only [hχzero, zero_apply, hHzero, map_zero]
  have hQpoint (q : Fin n → ℝ) : Q q = W q * fderiv ℝ ψ q (H q) := by
    rw [← differentialCoordinates_pairing ψ q (H q)]
    simp only [dotProduct, Finset.mul_sum, Q, differentialCoordinates]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiv (q : Fin n → ℝ) : divergence L q =
      χ q * divergence F q + fderiv ℝ ψ q (H q) := by
    by_cases hq : q ∈ tsupport χ
    · have hFd : DifferentiableAt ℝ F q :=
        (hF.contDiffAt (hS.mem_nhds (hsχ hq))).differentiableAt (by simp)
      exact (divergence_smul χ F q ((hχ.differentiable (by simp)) q) hFd).trans
        (congrArg (fun t : ℝ => χ q * divergence F q + t) (hsympair q))
    · have hn : q ∉ tsupport L := fun h => hq (hL.2.2 h)
      have hzero : divergence L q = 0 := by
        rw [divergence_eq_sum, fderiv_of_notMem_tsupport ℝ hn]
        simp only [zero_apply, Pi.zero_apply, Finset.sum_const_zero]
      rw [hzero, ← hsympair q, fderiv_of_notMem_tsupport ℝ hq,
        zero_apply, image_eq_zero_of_notMem_tsupport hq, zero_mul, add_zero]
  have hpoint (q : Fin n → ℝ) : W q * divergence L q - Q q =
      χ q * W q * divergence F q := by
    rw [hdiv q, hQpoint q]
    ring
  have hcutI : Integrable (fun q => χ q * W q * divergence F q) μ :=
    (hIBP.1.sub hfirst.2.1).congr (Eventually.of_forall hpoint)
  have hcutEq : (∫ q, χ q * W q * divergence F q ∂μ) =
      -(∫ q, P q ∂μ) - (∫ q, Q q ∂μ) := by
    calc
      _ = ∫ q, W q * divergence L q - Q q ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun q => (hpoint q).symm))
      _ = (∫ q, W q * divergence L q ∂μ) - (∫ q, Q q ∂μ) :=
        integral_sub hIBP.1 hfirst.2.1
      _ = _ := by
        have hrepl : (∫ q, W q * divergence L q ∂μ) = -(∫ q, P q ∂μ) :=
          hIBP.2.2.trans (congrArg Neg.neg
            (integral_congr_ae (Eventually.of_forall hVP)))
        rw [hrepl]
  have hcoord := RiemannianGraphChartTestEquation.graph_coordinate_readouts
    (E := E) (M := M) (n := n) g e u z hgraph a θ hθ hcθ hsθ
  have hW : (W : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => θ q * u (basisInverseChart e a q) := hcoord.1
  have hsame : (fun q => χ q * W q * divergence F q) =ᵐ[μ]
      fun q => χ q * u (basisInverseChart e a q) * divergence F q := by
    filter_upwards [hW] with q he
    rw [he]
    by_cases hq : q ∈ tsupport χ
    · rw [hθone q hq, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  refine ⟨hcutI.congr hsame, hfirst.2.2.1, ?_⟩
  exact (integral_congr_ae hsame).symm.trans (hcutEq.trans hfirst.2.2.2)

/-- Joint actual Haar-L2 cutoff function and literal source, with the full weak
equation for every global compact smooth test. Both representatives are bound
to the SAME original graph pair, with the actual energy inclusion proved.
No L2 class, weak equation or desired convergence is supplied as a premise. -/
theorem graph_cutoff_l2_equation_data
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (hθone : ∀ q ∈ tsupport χ, θ q = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let G := basisCoordinateMetric g e a
    let U := graphEnergyLift g e u z
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    ∃ w F : Lp ℝ 2 μ,
      (w : (Fin n → ℝ) → ℝ) =ᵐ[μ] (fun q => χ q * u (basisInverseChart e a q)) ∧
      (F : (Fin n → ℝ) → ℝ) =ᵐ[μ] cutoffRhsRaw g e a χ z W V ∧
      energyInclusion g e U = u ∧
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Integrable (fun q => w q * divergence (metricFlux G ψ) q) μ ∧
          Integrable (fun q => F q * ψ q) μ ∧
          (∫ q, w q * divergence (metricFlux G ψ) q ∂μ) = ∫ q, F q * ψ q ∂μ := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let U : energyHilbert g e := graphEnergyLift g e u z
  let W : Lp ℝ 2 μ := readout g e a θ hθ hcθ hsθ none U
  let V : Fin n → Lp ℝ 2 μ := fun j => readout g e a θ hθ hcθ hsθ (some j) U
  obtain ⟨F, hF, hinc⟩ := graph_cutoff_source_data g e u z hgraph
    a θ hθ hcθ hsθ χ hχ hcχ hsχ
  have hcoord := RiemannianGraphChartTestEquation.graph_coordinate_readouts
    (E := E) (M := M) (n := n) g e u z hgraph a θ hθ hcθ hsθ
  have hW : (W : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => θ q * u (basisInverseChart e a q) := hcoord.1
  have hsame : (fun q => χ q * W q) =ᵐ[μ]
      fun q => χ q * u (basisInverseChart e a q) := by
    filter_upwards [hW] with q he
    rw [he]
    by_cases hq : q ∈ tsupport χ
    · rw [hθone q hq, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  have hm : MemLp (fun q => χ q * W q) 2 μ :=
    compact_coefficient_mul_memLp W χ hχ.continuous hcχ
  let w : Lp ℝ 2 μ := hm.toLp (fun q => χ q * W q)
  have hw : (w : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => χ q * u (basisInverseChart e a q) := hm.coeFn_toLp.trans hsame
  refine ⟨w, F, hw, hF, hinc, ?_⟩
  intro ψ hψ hcψ
  have heq := graph_cutoff_weak_equation g e u z hgraph
    a θ hθ hcθ hsθ χ hχ hcχ hsχ hθone ψ hψ hcψ
  have hwtest : (fun q => w q * divergence (metricFlux (basisCoordinateMetric g e a) ψ) q)
      =ᵐ[μ] (fun q => χ q * u (basisInverseChart e a q) *
        divergence (metricFlux (basisCoordinateMetric g e a) ψ) q) := by
    filter_upwards [hw] with q hq
    rw [hq]
  have hFtest : (fun q => F q * ψ q) =ᵐ[μ]
      (fun q => cutoffRhsRaw g e a χ z W V q * ψ q) := by
    filter_upwards [hF] with q hq
    rw [hq]
  exact ⟨heq.1.congr hwtest.symm, heq.2.1.congr hFtest.symm,
    (integral_congr_ae hwtest).trans (heq.2.2.trans (integral_congr_ae hFtest).symm)⟩

open NumStability.Analysis.PartialDifferentialEquations
open DivergenceMollifierCommutator

/-- The canonical cutoff readout itself has the literal source equation and
the actual coordinate weak derivatives already proved by energy completion.
No new weak-gradient hypothesis is introduced. -/
theorem graph_cutoff_readout_equation_data
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (θ : (Fin n → ℝ) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ basisChartTarget e a)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (hθone : ∀ q ∈ tsupport χ, θ q = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let G := basisCoordinateMetric g e a
    let U := graphEnergyLift g e u z
    let W := readout g e a θ hθ hcθ hsθ none U
    let V := fun j => readout g e a θ hθ hcθ hsθ (some j) U
    let w := readout g e a χ hχ hcχ hsχ none U
    let v := fun j => readout g e a χ hχ hcχ hsχ (some j) U
    ∃ F : Lp ℝ 2 μ,
      (w : (Fin n → ℝ) → ℝ) =ᵐ[μ] (fun q => χ q * u (basisInverseChart e a q)) ∧
      (F : (Fin n → ℝ) → ℝ) =ᵐ[μ] cutoffRhsRaw g e a χ z W V ∧
      (∀ j, WeakDerivative μ w (v j) (Pi.single j 1)) ∧
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Integrable (fun q => w q * divergence (metricFlux G ψ) q) μ ∧
          Integrable (fun q => F q * ψ q) μ ∧
          (∫ q, w q * divergence (metricFlux G ψ) q ∂μ) = ∫ q, F q * ψ q ∂μ := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let U := graphEnergyLift g e u z
  let w := readout g e a χ hχ hcχ hsχ none U
  let v := fun j => readout g e a χ hχ hcχ hsχ (some j) U
  obtain ⟨w', F, hw', hF, hinc, heq⟩ := graph_cutoff_l2_equation_data g e u z hgraph
    a θ hθ hcθ hsθ χ hχ hcχ hsχ hθone
  have hw : (w : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => χ q * u (basisInverseChart e a q) := by
    have h := value_readout_ae g e a χ hχ hcχ hsχ U
    have hincU : energyInclusion g e U = u := hinc
    rw [hincU] at h
    exact h
  have hident : w' = w := Lp.ext (hw'.trans hw.symm)
  refine ⟨F, hw, hF, ?_, ?_⟩
  · intro j ψ hψ hcψ
    exact readout_weak_derivative g e a χ hχ hcχ hsχ j U ψ hψ hcψ
  · simpa only [hident] using heq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The literal compact coefficient extension used by the analytic commutator.
It is constructed from the actual density and inverse Gram, not supplied. -/
def cutoffMetricCoefficient (a : M) (η : (Fin n → ℝ) → ℝ) (i j : Fin n)
    (q : Fin n → ℝ) : ℝ :=
  η q * (metricDensity (basisCoordinateMetric g e a) q *
    (basisCoordinateMetric g e a q)⁻¹ i j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Actual local metric smoothness and compact cutoff zero germs prove global
smoothness, compactness and support control of every literal coefficient. -/
theorem cutoff_metric_coefficients_regular (a : M) (η : (Fin n → ℝ) → ℝ)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a) (i j : Fin n) :
    ContDiff ℝ ∞ (cutoffMetricCoefficient g e a η i j) ∧
      HasCompactSupport (cutoffMetricCoefficient g e a η i j) ∧
      tsupport (cutoffMetricCoefficient g e a η i j) ⊆ tsupport η := by
  let G := basisCoordinateMetric g e a
  let S := basisChartTarget e a
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG := basisCoordinateMetric_contDiffOn g e a
  have hp := basisCoordinateMetric_posDef g e a
  have hl : ContDiffOn ℝ ∞ (cutoffMetricCoefficient g e a η i j) S :=
    hη.contDiffOn.mul ((sqrt_det_contDiffOn G S hG hp).mul
      (inverse_metric_entry_contDiffOn G S hG hp i j))
  have hs : tsupport (cutoffMetricCoefficient g e a η i j) ⊆ tsupport η :=
    tsupport_mul_subset_left
  refine ⟨?_, hcη.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport η
  · exact hl.contDiffAt (hS.mem_nhds (hsη hq))
  · have hn : q ∉ tsupport (cutoffMetricCoefficient g e a η i j) := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- True neighborhood contact, including the derivative contact used below.
A mere pointwise cutoff value is not used to infer this germ. -/
theorem cutoff_metric_coefficient_contact (a : M) (η : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) (hη : η =ᶠ[𝓝 q] 1) (i j : Fin n) :
    cutoffMetricCoefficient g e a η i j =ᶠ[𝓝 q]
      (fun y => metricDensity (basisCoordinateMetric g e a) y *
        (basisCoordinateMetric g e a y)⁻¹ i j) := by
  filter_upwards [hη] with y hy
  simp only [cutoffMetricCoefficient, hy, Pi.one_apply, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The actual compact coefficient extension is symmetric everywhere, even
outside the chart where the cutoff is zero. -/
theorem cutoff_metric_coefficients_symmetric (a : M) (η : (Fin n → ℝ) → ℝ)
    (hsη : tsupport η ⊆ basisChartTarget e a) (i j : Fin n) :
    cutoffMetricCoefficient g e a η i j = cutoffMetricCoefficient g e a η j i := by
  funext q
  by_cases hq : q ∈ basisChartTarget e a
  · have hsym : (basisCoordinateMetric g e a q).IsSymm := by
      change (basisCoordinateMetric g e a q).transpose = _
      have h := (basisCoordinateMetric_posDef g e a q hq).isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact congrArg (fun t : ℝ => η q * (metricDensity (basisCoordinateMetric g e a) q * t))
      (hsym.inv.apply j i)
  · have hz : η q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hsη h))
    simp only [cutoffMetricCoefficient, hz, zero_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- A genuine smooth outer cutoff exists around every compact subset of the
actual chart target. It equals one on a neighborhood of every point of K,
has compact support strictly inside the target, and takes values in [0,1]. -/
theorem exists_outer_chart_cutoff (a : M) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hKS : K ⊆ basisChartTarget e a) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ basisChartTarget e a ∧ Set.range η ⊆ Icc 0 1 ∧
      ∀ q ∈ K, η =ᶠ[𝓝 q] 1 := by
  obtain ⟨V, hV, hKV, hVS, hcV⟩ := exists_open_between_and_isCompact_closure hK
    (basisChartTarget_isOpen e a) hKS
  obtain ⟨O, hO, hVO, hOS, hcO⟩ := exists_open_between_and_isCompact_closure hcV
    (basisChartTarget_isOpen e a) hVS
  obtain ⟨η, hη, hrange, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (𝓘(ℝ, Fin n → ℝ)) (n := (⊤ : ℕ∞)) hO (isClosed_closure (s := V)) hVO
  have htsupp : tsupport η = closure O := by rw [tsupport, hsupp]
  refine ⟨η, hη.contDiff, ?_, ?_, hrange, ?_⟩
  · change IsCompact (tsupport η)
    rwa [htsupp]
  · rwa [htsupp]
  · intro q hq
    filter_upwards [hV.mem_nhds (hKV hq)] with y hy
    exact (hone y).mp (subset_closure hy)

private def extendedTestFlux (a : M) (η ψ : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, cutoffMetricCoefficient g e a η i j q *
    fderiv ℝ ψ q (Pi.single i 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem extendedTestFlux_regular (a : M) (η ψ : (Fin n → ℝ) → ℝ)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (extendedTestFlux g e a η ψ) ∧
      HasCompactSupport (extendedTestFlux g e a η ψ) := by
  have hc (i j : Fin n) := cutoff_metric_coefficients_regular g e a η hη hcη hsη i j
  have hs : tsupport (extendedTestFlux g e a η ψ) ⊆ tsupport η := by
    apply closure_minimal _ (isClosed_tsupport η)
    intro q hq
    by_contra hn
    have hηzero : η q = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hq
    ext j
    simp only [extendedTestFlux, cutoffMetricCoefficient, hηzero, zero_mul,
      Finset.sum_const_zero, Pi.zero_apply]
  refine ⟨?_, hcη.of_isClosed_subset (isClosed_tsupport _) hs⟩
  apply contDiff_pi.mpr
  intro j
  apply ContDiff.sum
  intro i _
  exact (hc i j).1.mul ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem extendedTestFlux_contact (a : M) (η ψ : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) (hq : q ∈ basisChartTarget e a) (hη : η =ᶠ[𝓝 q] 1) :
    extendedTestFlux g e a η ψ =ᶠ[𝓝 q] metricFlux (basisCoordinateMetric g e a) ψ := by
  filter_upwards [hη, (basisChartTarget_isOpen e a).mem_nhds hq] with y hy hys
  have hsym : (basisCoordinateMetric g e a y).IsSymm := by
    change (basisCoordinateMetric g e a y).transpose = _
    have h := (basisCoordinateMetric_posDef g e a y hys).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  ext j
  change (∑ i, cutoffMetricCoefficient g e a η i j y *
    fderiv ℝ ψ y (Pi.single i 1)) = metricFlux (basisCoordinateMetric g e a) ψ y j
  rw [metricFlux_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (η y * (metricDensity (basisCoordinateMetric g e a) y *
    (basisCoordinateMetric g e a y)⁻¹ i j)) * _ = _
  rw [show η y = 1 from hy, one_mul, hsym.inv.apply j i]

/-- Actual compact coefficient extensions and the proved cutoff PDE give a
literal L2 source for the distributional flux of canonical cutoff weak
derivatives. No weak PDE or coefficient extension is supplied as a premise. -/
theorem graph_cutoff_extended_flux_data
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ basisChartTarget e a)
    (hone : ∀ q ∈ tsupport χ, η =ᶠ[𝓝 q] 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let U := graphEnergyLift g e u z
    let W := readout g e a η hη hcη hsη none U
    let V := fun j => readout g e a η hη hcη hsη (some j) U
    let w := readout g e a χ hχ hcχ hsχ none U
    let v := fun j => readout g e a χ hχ hcχ hsχ (some j) U
    let A := cutoffMetricCoefficient g e a η
    ∃ F : Lp ℝ 2 μ,
      (w : (Fin n → ℝ) → ℝ) =ᵐ[μ] (fun q => χ q * u (basisInverseChart e a q)) ∧
      (F : (Fin n → ℝ) → ℝ) =ᵐ[μ] cutoffRhsRaw g e a χ z W V ∧
      (∀ j, WeakDerivative μ w (v j) (Pi.single j 1)) ∧
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ q, F q * ψ q ∂μ) = weakFlux μ A (fun j => Pi.single j 1) v ψ := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let U := graphEnergyLift g e u z
  let w := readout g e a χ hχ hcχ hsχ none U
  let v := fun j => readout g e a χ hχ hcχ hsχ (some j) U
  let A := cutoffMetricCoefficient g e a η
  obtain ⟨F, hw, hF, hv, heq⟩ := graph_cutoff_readout_equation_data g e u z hgraph
    a η hη hcη hsη χ hχ hcχ hsχ (fun q hq => (hone q hq).eq_of_nhds)
  refine ⟨F, hw, hF, hv, ?_⟩
  intro ψ hψ hcψ
  let B := extendedTestFlux g e a η ψ
  have hB := extendedTestFlux_regular g e a η ψ hη hcη hsη hψ
  have hIBP := readout_compact_flux_ibp g e a χ hχ hcχ hsχ U B hB.1 hB.2
  have hcontact : (fun q => w q * divergence B q) =ᵐ[μ]
      fun q => w q * divergence (metricFlux (basisCoordinateMetric g e a) ψ) q := by
    filter_upwards [hw] with q hwq
    by_cases hq : q ∈ tsupport χ
    · have hgerm := extendedTestFlux_contact g e a η ψ q (hsχ hq) (hone q hq)
      have hd : divergence B q = divergence (metricFlux (basisCoordinateMetric g e a) ψ) q := by
        change LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ B q).toLinearMap = _
        rw [hgerm.fderiv_eq]
        rfl
      rw [hd]
    · have hwzero : w q = 0 := by
        rw [hwq, image_eq_zero_of_notMem_tsupport hq, zero_mul]
      simp only [hwzero, zero_mul]
  have hI (i j : Fin n) : Integrable (fun q =>
      A i j q * v j q * fderiv ℝ ψ q (Pi.single i 1)) μ := by
    have hr := cutoff_metric_coefficients_regular g e a η hη hcη hsη i j
    have hi := haar_test_product_integrable (v j)
      (fun q => A i j q * fderiv ℝ ψ q (Pi.single i 1))
      (hr.1.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
      hr.2.1.mul_right
    exact hi.congr (Eventually.of_forall (fun q => by ring))
  have hsum : (∫ q, ∑ j, v j q * B q j ∂μ) =
      ∑ j, ∑ i, ∫ q, A i j q * v j q * fderiv ℝ ψ q (Pi.single i 1) ∂μ := by
    rw [show (fun q => ∑ j, v j q * B q j) =
        (fun q => ∑ j, ∑ i, A i j q * v j q * fderiv ℝ ψ q (Pi.single i 1)) from by
      funext q
      apply Finset.sum_congr rfl
      intro j _
      change v j q * (∑ i, A i j q * fderiv ℝ ψ q (Pi.single i 1)) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hI i j))]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finsetSum _ (fun i _ => hI i j)
  calc
    (∫ q, F q * ψ q ∂μ) = ∫ q, w q *
        divergence (metricFlux (basisCoordinateMetric g e a) ψ) q ∂μ := (heq ψ hψ hcψ).2.2.symm
    _ = ∫ q, w q * divergence B q ∂μ := (integral_congr_ae hcontact).symm
    _ = -(∫ q, ∑ j, v j q * B q j ∂μ) := hIBP.2.2
    _ = _ := by rw [hsum]; rfl

/-- Actual local graph approximation for the same cutoff original graph
function. Both actual coefficient contact and the full weak equation are
derived above. A genuine fixed smooth compact nonnegative unit-mass kernel
is ordinary input data, not a supplied approximation/convergence callback.
Global gluing and interval-preserving graph-core approximation remain later. -/
theorem graph_cutoff_mollified_graph_sequence
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ basisChartTarget e a)
    (hone : ∀ q ∈ tsupport χ, η =ᶠ[𝓝 q] 1)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let U := graphEnergyLift g e u z
    let W := readout g e a η hη hcη hsη none U
    let V := fun j => readout g e a η hη hcη hsη (some j) U
    let w := readout g e a χ hχ hcχ hsχ none U
    let A := cutoffMetricCoefficient g e a η
    ∃ F : Lp ℝ 2 μ, ∃ Z : ℕ → Lp ℝ 2 μ,
      (w : (Fin n → ℝ) → ℝ) =ᵐ[μ] (fun q => χ q * u (basisInverseChart e a q)) ∧
      (F : (Fin n → ℝ) → ℝ) =ᵐ[μ] cutoffRhsRaw g e a χ z W V ∧
      (∀ k, (Z k : (Fin n → ℝ) → ℝ) =ᵐ[μ] fun x =>
        divergenceOperator A (fun j => Pi.single j 1)
          (mollify μ (HaarMollificationL2.kernel κ k) w) x) ∧
      (∀ k, ContDiff ℝ ∞ (mollify μ (HaarMollificationL2.kernel κ k) w)) ∧
      Tendsto (fun k => HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k w)
        atTop (𝓝 w) ∧ Tendsto Z atTop (𝓝 F) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let U := graphEnergyLift g e u z
  let w := readout g e a χ hχ hcχ hsχ none U
  let v := fun j => readout g e a χ hχ hcχ hsχ (some j) U
  let A := cutoffMetricCoefficient g e a η
  obtain ⟨F, hw, hF, hv, hsource⟩ := graph_cutoff_extended_flux_data g e u z hgraph
    a χ hχ hcχ hsχ η hη hcη hsη hone
  have hA (i j : Fin n) := cutoff_metric_coefficients_regular g e a η hη hcη hsη i j
  obtain ⟨Z, hZ, hsmooth, hwlim, hZlim⟩ := mollified_graph_sequence μ κ hκ hcκ hκ0 hκ1
    A (fun i j => (hA i j).1) (fun i j => (hA i j).2.1)
    (fun j => Pi.single j 1) w v hv F hsource
  exact ⟨F, Z, hw, hF, hZ, hsmooth, hwlim, hZlim⟩


end NumStability.Geometry.Manifold.RiemannianGraphCutoffSource

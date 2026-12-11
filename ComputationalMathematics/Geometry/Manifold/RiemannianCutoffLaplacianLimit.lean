import ComputationalMathematics.Analysis.Geometry.CoordinateMetricProductCalculus
import ComputationalMathematics.Geometry.Manifold.RiemannianGraphCutoffEquation
import ComputationalMathematics.Geometry.Manifold.RiemannianReadoutMollifiedDerivative

/-!
# Cutoff Laplacian expansion and local reduction

These statements identify actual coordinate operators
and actual compact cutoff terms, preserving the original norms and every finite
dimension. No global graph approximation is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianCutoffLaplacianLimit

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateMetricProductCalculus
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Analysis.PartialDifferentialEquations
open DivergenceMollifierCommutator HaarMollificationL2
open RiemannianChartWeakEquation RiemannianGraphChartFluxEquation RiemannianReadoutMollifiedDerivative
open RiemannianGraphCutoffSource RiemannianChartL2Localization
open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianVolumeGluing RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianLaplacianL2 RiemannianSmoothL2Core RiemannianGraphChartTestEquation
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

section Coordinate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Neighborhood equality controls the actual flux divergence even when the
metric is only defined by its arbitrary total coordinate extension. -/
theorem divergence_metricFlux_congr_germ
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f h : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) (he : f =ᶠ[𝓝 p] h) :
    divergence (metricFlux G f) p = divergence (metricFlux G h) p := by
  have hv : metricFlux G f =ᶠ[𝓝 p] metricFlux G h := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr he] with q hq
    ext i
    simp only [metricFlux_apply, hq.fderiv_eq]
  unfold divergence
  rw [hv.fderiv_eq]

/-- Constants have zero actual density-weighted flux divergence, without
metric regularity assumptions. -/
theorem divergence_metricFlux_const
    (G : CoordinateVector ι → Matrix ι ι ℝ) (c : ℝ) (p : CoordinateVector ι) :
    divergence (metricFlux G (fun _ => c)) p = 0 := by
  have hz : metricFlux G (fun _ => c) = 0 := by
    ext q i
    simp [metricFlux_apply]
  rw [hz, divergence_eq_sum]
  simp

/-- Exact finite-coordinate cross term, with the actual inverse metric and
the full factor two. It is not supplied as a coefficient profile. -/
theorem differential_metricGradient_cross
    (G : CoordinateVector ι → Matrix ι ι ℝ) (σ v : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) :
    2 * fderiv ℝ σ p (metricGradient G v p) =
      ∑ j, metricCrossCoefficient G σ j p * fderiv ℝ v p (Pi.single j 1) := by
  rw [← differentialCoordinates_pairing σ p (metricGradient G v p)]
  change 2 * (∑ i, fderiv ℝ σ p (Pi.single i 1) *
      (∑ j, (G p)⁻¹ i j * fderiv ℝ v p (Pi.single j 1))) = _
  simp only [metricCrossCoefficient, inverseMetricTestCoefficient,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual local Laplacian of a cutoff product has precisely the three
principal, derivative and value terms used in chart L2 transport. -/
theorem metricLaplacian_cutoff_expansion
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (σ v : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ) (hv : ContDiff ℝ ∞ v)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    metricLaplacian G (σ * v) p =
      inverseDensityTestCoefficient G σ p * divergence (metricFlux G v) p +
      (∑ j, metricCrossCoefficient G σ j p * fderiv ℝ v p (Pi.single j 1)) +
      metricLaplacian G σ p * v p := by
  have hr : metricDensity G p ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos p hp).det_pos).ne'
  have hd := density_mul_metricLaplacian G S hS hG hpos v hv.contDiffOn p hp
  have hpv : inverseDensityTestCoefficient G σ p * divergence (metricFlux G v) p =
      σ p * metricLaplacian G v p := by
    rw [← hd]
    simp only [inverseDensityTestCoefficient, mul_assoc, inv_mul_cancel_left₀ hr]
  rw [hpv, metricLaplacian_mul G S hS hG hpos σ v hσ hv p hp,
    differential_metricGradient_cross]
  ring

/-- The actual finite divergence-form sum is the literal trace divergence
of its genuine coefficient-times-derivative vector field. -/
theorem divergenceOperator_eq_divergence_sum
    (A : ι → ι → CoordinateVector ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (v : CoordinateVector ι → ℝ) (hv : ContDiff ℝ ∞ v) (p : CoordinateVector ι) :
    divergenceOperator A (fun j => Pi.single j 1) v p =
      divergence (fun q i => ∑ j, A i j q * fderiv ℝ v q (Pi.single j 1)) p := by
  let H : CoordinateVector ι → CoordinateVector ι :=
    fun q i => ∑ j, A i j q * fderiv ℝ v q (Pi.single j 1)
  have hprod (i j : ι) : ContDiff ℝ ∞
      (fun q => A i j q * fderiv ℝ v q (Pi.single j 1)) :=
    (hA i j).mul ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hH : ContDiff ℝ ∞ H := by
    apply contDiff_pi.mpr
    intro i
    exact ContDiff.sum (fun j _ => hprod i j)
  unfold divergenceOperator
  rw [divergence_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let ev : CoordinateVector ι →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd := (ev.hasFDerivAt (x := H p)).comp p
    ((hH.differentiable (by simp)) p).hasFDerivAt
  have he : fderiv ℝ H p (Pi.single i 1) i =
      fderiv ℝ (fun q => H q i) p (Pi.single i 1) :=
    (congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L (Pi.single i 1)) hd.fderiv).symm
  change _ = fderiv ℝ H p (Pi.single i 1) i
  rw [he]
  change _ = fderiv ℝ (fun q => ∑ j, A i j q * fderiv ℝ v q (Pi.single j 1)) p (Pi.single i 1)
  rw [fderiv_fun_sum (fun j _ => ((hprod i j).differentiable (by simp)) p)]
  simp only [sum_apply]

end Coordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
/-- On a genuine outer-cutoff-one germ, every lower-order part of its
literal derived source vanishes and its leading term is the original z. -/
theorem cutoffRhsRaw_eq_density_on_one_germ
    (a : M) (η : (Fin n → ℝ) → ℝ)
    (z : Lp ℝ 2 (normalizedChartVolume g e))
    (W : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar)
    (V : Fin n → Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar)
    (q : Fin n → ℝ) (hq : η =ᶠ[𝓝 q] 1) :
    cutoffRhsRaw g e a η z W V q =
      metricDensity (basisCoordinateMetric g e a) q * z (basisInverseChart e a q) := by
  have hη : η q = 1 := hq.eq_of_nhds
  have hd : fderiv ℝ η q = 0 := by
    rw [hq.fderiv_eq]
    simp
  have hdiv : divergence (metricFlux (basisCoordinateMetric g e a) η) q = 0 :=
    (divergence_metricFlux_congr_germ _ η (fun _ => 1) q hq).trans
      (divergence_metricFlux_const _ 1 q)
  simp only [cutoffRhsRaw, hη, one_mul, fluxTestCoefficient, hd,
    zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    hdiv, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
/-- The actual principal weight cancels the density of the actual source
on the inner support. Outside it, the genuine cutoff is zero. -/
theorem inverse_density_weighted_cutoffRhsRaw
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (z : Lp ℝ 2 (normalizedChartVolume g e))
    (W : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar)
    (V : Fin n → Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    (fun q => inverseDensityTestCoefficient (basisCoordinateMetric g e a) σ q *
      cutoffRhsRaw g e a η z W V q) =
      fun q => σ q * z (basisInverseChart e a q) := by
  funext q
  by_cases hq : q ∈ tsupport σ
  · rw [cutoffRhsRaw_eq_density_on_one_germ g e a η z W V q (hone q hq)]
    have hr : metricDensity (basisCoordinateMetric g e a) q ≠ 0 :=
      (Real.sqrt_pos.mpr (basisCoordinateMetric_posDef g e a q (hsσ hq)).det_pos).ne'
    simp only [inverseDensityTestCoefficient, mul_assoc, inv_mul_cancel_left₀ hr]
  · have hz : σ q = 0 := image_eq_zero_of_notMem_tsupport hq
    simp only [inverseDensityTestCoefficient, hz, zero_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The actual smooth coefficient extension agrees with the genuine
metric flux divergence at every true cutoff-one germ. -/
theorem cutoff_divergenceOperator_contact
    (a : M) (β : (Fin n → ℝ) → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hcβ : HasCompactSupport β) (hsβ : tsupport β ⊆ basisChartTarget e a)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ ∞ v)
    (q : Fin n → ℝ) (hone : β =ᶠ[𝓝 q] 1) :
    divergenceOperator (cutoffMetricCoefficient g e a β) (fun j => Pi.single j 1) v q =
      divergence (metricFlux (basisCoordinateMetric g e a) v) q := by
  have hA (i j : Fin n) := (cutoff_metric_coefficients_regular g e a β hβ hcβ hsβ i j).1
  rw [divergenceOperator_eq_divergence_sum _ hA v hv q]
  have he : (fun y i => ∑ j, cutoffMetricCoefficient g e a β i j y *
      fderiv ℝ v y (Pi.single j 1)) =ᶠ[𝓝 q] metricFlux (basisCoordinateMetric g e a) v := by
    filter_upwards [hone] with y hy
    ext i
    simp only [metricFlux_apply, cutoffMetricCoefficient, hy, Pi.one_apply, one_mul]
  unfold divergence
  rw [he.fderiv_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Exact three-term identity with the actual globally extended local
operator. Outside the inner support every term has its genuine zero germ;
no metric extension regularity or source contact is required there. -/
theorem metricLaplacian_cutoff_extended_operator
    (a : M) (σ β : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hβ : ContDiff ℝ ∞ β) (hcβ : HasCompactSupport β)
    (hsβ : tsupport β ⊆ basisChartTarget e a)
    (hone : ∀ q ∈ tsupport σ, β =ᶠ[𝓝 q] 1)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ ∞ v) (q : Fin n → ℝ) :
    metricLaplacian (basisCoordinateMetric g e a) (σ * v) q =
      inverseDensityTestCoefficient (basisCoordinateMetric g e a) σ q *
        divergenceOperator (cutoffMetricCoefficient g e a β) (fun j => Pi.single j 1) v q +
      (∑ j, metricCrossCoefficient (basisCoordinateMetric g e a) σ j q *
        fderiv ℝ v q (Pi.single j 1)) +
      metricLaplacian (basisCoordinateMetric g e a) σ q * v q := by
  let G := basisCoordinateMetric g e a
  by_cases hq : q ∈ tsupport σ
  · rw [cutoff_divergenceOperator_contact g e a β hβ hcβ hsβ v hv q (hone q hq)]
    exact metricLaplacian_cutoff_expansion G (basisChartTarget e a)
      (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
      (basisCoordinateMetric_posDef g e a) σ v hσ hv q (hsσ hq)
  · have hz : σ q = 0 := image_eq_zero_of_notMem_tsupport hq
    have hd : fderiv ℝ σ q = 0 := fderiv_of_notMem_tsupport ℝ hq
    have hσzero := notMem_tsupport_iff_eventuallyEq.mp hq
    have hvzero : σ * v =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [hσzero] with y hy
      simp only [Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
    have hLσ : metricLaplacian (basisCoordinateMetric g e a) σ q = 0 :=
      (metricLaplacian_congr_germ G σ (fun _ => 0) q hσzero).trans
        (metricLaplacian_const G 0 q)
    have hLv : metricLaplacian G (σ * v) q = 0 :=
      (metricLaplacian_congr_germ G (σ * v) (fun _ => 0) q hvzero).trans
        (metricLaplacian_const G 0 q)
    change metricLaplacian G (σ * v) q = _
    simp only [hLv, inverseDensityTestCoefficient, hz, zero_mul,
      metricCrossCoefficient, inverseMetricTestCoefficient, hd,
      zero_apply, mul_zero, Finset.sum_const_zero, hLσ, add_zero]

/-- The principal term of the actual outer-cutoff graph sequence converges
in normalized manifold L2 to the literal inner cutoff times the SAME z.
Both outer cutoffs are ordinary smooth functions with true one germs; their
source PDE, integrability, actual operator sequence and limit are derived. -/
theorem principal_cutoff_graph_sequence
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (σ η β : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a)
    (hβ : ContDiff ℝ ∞ β) (hcβ : HasCompactSupport β)
    (hsβ : tsupport β ⊆ basisChartTarget e a)
    (hηone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (hβone : ∀ q ∈ tsupport η, β =ᶠ[𝓝 q] 1)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ q, 0 ≤ κ q) (hκ1 : (∫ q, κ q ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let ν := normalizedChartVolume g e
    let w := readout g e a η hη hcη hsη none (graphEnergyLift g e u z)
    let A := cutoffMetricCoefficient g e a β
    let τ := inverseDensityTestCoefficient (basisCoordinateMetric g e a) σ
    ∃ T : Lp ℝ 2 ν, ∃ P : ℕ → Lp ℝ 2 ν,
      (T : M → ℝ) =ᵐ[ν] supportedPullback e a (fun q => σ q * z (basisInverseChart e a q)) ∧
      (∀ k, (P k : M → ℝ) =ᵐ[ν] supportedPullback e a (fun q => τ q *
        divergenceOperator A (fun j => Pi.single j 1) (mollify μ (kernel κ k) w) q)) ∧
      Tendsto P atTop (𝓝 T) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let G := basisCoordinateMetric g e a
  let τ := inverseDensityTestCoefficient G σ
  have hτ := inverse_density_test_coefficient_regular G (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ
  let L := cutoffL2CLM g e a τ hτ.1.continuous hτ.2.1 (hτ.2.2.trans hsσ)
  obtain ⟨F, Z, hw, hF, hZ, hsmooth, hwlim, hZlim⟩ :=
    graph_cutoff_mollified_graph_sequence g e u z hgraph a η hη hcη hsη β hβ hcβ hsβ
      hβone κ hκ hcκ hκ0 hκ1
  have hAC : metricCoordinateMeasure G (basisChartTarget e a) ≪ μ :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  refine ⟨L F, fun k => L (Z k), ?_, ?_, ?_⟩
  · have he : (fun q => τ q * F q) =ᵐ[μ]
        (fun q => σ q * z (basisInverseChart e a q)) := by
      filter_upwards [hF] with q hq
      rw [hq]
      exact congrFun (inverse_density_weighted_cutoffRhsRaw g e a σ η hsσ hηone z _ _) q
    exact (cutoffL2_ae g e a τ hτ.1.continuous hτ.2.1 (hτ.2.2.trans hsσ) F).trans
      (supportedPullback_congr_of_coordinate_ae g e a (hAC.ae_le he))
  · intro k
    have he' : (fun q => τ q * Z k q) =ᵐ[metricCoordinateMeasure G (basisChartTarget e a)]
        (fun q => τ q * divergenceOperator (cutoffMetricCoefficient g e a β)
          (fun j => Pi.single j 1) (mollify μ (kernel κ k)
            (readout g e a η hη hcη hsη none (graphEnergyLift g e u z))) q) := by
      filter_upwards [hAC.ae_le (hZ k)] with q hq
      exact congrArg (fun t : ℝ => τ q * t) hq
    exact (cutoffL2_ae g e a τ hτ.1.continuous hτ.2.1 (hτ.2.2.trans hsσ) (Z k)).trans
      (supportedPullback_congr_of_coordinate_ae g e a he')
  · exact L.continuous.continuousAt.tendsto.comp hZlim

/-- The actual compact first-order coefficient as a chart L2 map. -/
def crossCoefficientLocalization
    (a : M) (σ : (Fin n → ℝ) → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ basisChartTarget e a) (j : Fin n) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  let H := metric_cross_coefficient_regular (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ j
  cutoffL2CLM g e a (metricCrossCoefficient (basisCoordinateMetric g e a) σ j)
    H.1.continuous H.2.1 (H.2.2.trans hsσ)

/-- The actual compact Laplacian-of-cutoff value coefficient as a chart L2 map. -/
def laplacianCoefficientLocalization
    (a : M) (σ : (Fin n → ℝ) → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ basisChartTarget e a) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  let H := metric_laplacian_cutoff_regular (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ
  cutoffL2CLM g e a (metricLaplacian (basisCoordinateMetric g e a) σ)
    H.1.continuous H.2.1 (H.2.2.trans hsσ)

/-- All actual lower-order cutoff terms together are a bounded linear map
on the existing energy completion. No global cancellation is assumed. -/
def cutoffLowerOrderCLM
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a) :
    energyHilbert g e →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  (∑ j : Fin n, (crossCoefficientLocalization g e a σ hσ hcσ hsσ j).comp
    (readout g e a η hη hcη hsη (some j))) +
    (laplacianCoefficientLocalization g e a σ hσ hcσ hsσ).comp
      (readout g e a η hη hcη hsη none)

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coe_sum {J : Type*} [DecidableEq J]
    (s : Finset J) (v : J → Lp ℝ 2 (normalizedChartVolume g e)) :
    (↑(∑ i ∈ s, v i) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => ∑ i ∈ s, v i p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using!
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := normalizedChartVolume g e))
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with p hp hs
    simpa only [Finset.sum_insert hi, Pi.add_apply, hs] using hp

/-- The literal cutoff Laplacian of the SAME smooth local convolutions has
an actual normalized-L2 sequence converging to inner-cutoff z plus the
bounded linear lower-order energy terms. No desired limit/PDE or H2 regularity
is supplied as a premise. Their finite global cancellation is a later step. -/
theorem local_cutoff_laplacian_sequence
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (σ η β : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a)
    (hβ : ContDiff ℝ ∞ β) (hcβ : HasCompactSupport β)
    (hsβ : tsupport β ⊆ basisChartTarget e a)
    (hηone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (hβone : ∀ q ∈ tsupport η, β =ᶠ[𝓝 q] 1)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ q, 0 ≤ κ q) (hκ1 : (∫ q, κ q ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let ν := normalizedChartVolume g e
    let U := graphEnergyLift g e u z
    let w := readout g e a η hη hcη hsη none U
    ∃ T : Lp ℝ 2 ν, ∃ Q : ℕ → Lp ℝ 2 ν,
      (T : M → ℝ) =ᵐ[ν] supportedPullback e a (fun q => σ q * z (basisInverseChart e a q)) ∧
      (∀ k, (Q k : M → ℝ) =ᵐ[ν] supportedPullback e a
        (metricLaplacian (basisCoordinateMetric g e a) (σ * mollify μ (kernel κ k) w))) ∧
      Tendsto Q atTop (𝓝 (T + cutoffLowerOrderCLM g e a σ η hσ hcσ hsσ hη hcη hsη U)) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let ν := normalizedChartVolume g e
  let G := basisCoordinateMetric g e a
  let U := graphEnergyLift g e u z
  let w := readout g e a η hη hcη hsη none U
  let V := fun j => readout g e a η hη hcη hsη (some j) U
  let L := laplacianCoefficientLocalization g e a σ hσ hcσ hsσ
  let C := crossCoefficientLocalization g e a σ hσ hcσ hsσ
  let J := mollifier μ κ hκ hcκ hκ0 hκ1
  let v := fun k => mollify μ (kernel κ k) w
  have hL := metric_laplacian_cutoff_regular G (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ
  have hC (j : Fin n) := metric_cross_coefficient_regular G (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ j
  obtain ⟨T, P, hT, hP, hPlim⟩ := principal_cutoff_graph_sequence g e u z hgraph a σ η β
    hσ hcσ hsσ hη hcη hsη hβ hcβ hsβ hηone hβone κ hκ hcκ hκ0 hκ1
  have hD (j : Fin n) : ∃ D : ℕ → Lp ℝ 2 ν,
      (∀ k, (D k : M → ℝ) =ᵐ[ν] supportedPullback e a
        (fun q => metricCrossCoefficient G σ j q * fderiv ℝ (v k) q (Pi.single j 1))) ∧
      Tendsto D atTop (𝓝 (C j (V j))) := by
    obtain ⟨D, hD, hDlim⟩ := weighted_readout_mollified_derivative_sequence g e a η hη hcη hsη U
      (metricCrossCoefficient G σ j) (hC j).1.continuous (hC j).2.1 ((hC j).2.2.trans hsσ)
      κ hκ hcκ hκ0 hκ1
    exact ⟨D j, hD j, hDlim j⟩
  choose D hD hDlim using hD
  have hAC : metricCoordinateMeasure G (basisChartTarget e a) ≪ μ :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hvalue (k : ℕ) : (L (J k w) : M → ℝ) =ᵐ[ν]
      supportedPullback e a (fun q => metricLaplacian G σ q * v k q) := by
    have he : (fun q => metricLaplacian G σ q * J k w q) =ᵐ[
        metricCoordinateMeasure G (basisChartTarget e a)]
        (fun q => metricLaplacian G σ q * v k q) := by
      filter_upwards [hAC.ae_le (mollifier_ae μ κ hκ hcκ hκ0 hκ1 k w)] with q hq
      exact congrArg (fun t : ℝ => metricLaplacian G σ q * t) hq
    exact (cutoffL2_ae g e a (metricLaplacian G σ) hL.1.continuous hL.2.1
      (hL.2.2.trans hsσ) (J k w)).trans (supportedPullback_congr_of_coordinate_ae g e a he)
  have hβσ : ∀ q ∈ tsupport σ, β =ᶠ[𝓝 q] 1 := by
    intro q hq
    apply hβone q
    apply subset_tsupport η
    change η q ≠ 0
    rw [(hηone q hq).eq_of_nhds]
    norm_num
  have hv (k : ℕ) : ContDiff ℝ ∞ (v k) :=
    (mollifier_smooth_representative μ κ hκ hcκ hκ0 hκ1 k w).1
  refine ⟨T, fun k => P k + (∑ j, D j k) + L (J k w), hT, ?_, ?_⟩
  · intro k
    have hDs : ∀ᵐ p ∂ν, ∀ j, D j k p = supportedPullback e a
        (fun q => metricCrossCoefficient G σ j q * fderiv ℝ (v k) q (Pi.single j 1)) p :=
      ae_all_iff.mpr (fun j => hD j k)
    filter_upwards [Lp.coeFn_add (P k + ∑ j, D j k) (L (J k w)),
      Lp.coeFn_add (P k) (∑ j, D j k), coe_sum g e Finset.univ (fun j => D j k),
      hP k, hDs, hvalue k] with p hsum hsum' hds hp hd hl
    simp only [Pi.add_apply] at hsum hsum'
    rw [hsum, hsum', hds, hp, hl]
    by_cases hpchart : p ∈ (chartAt E a).source
    · simp only [supportedPullback, indicator_of_mem hpchart, Function.comp_apply]
      have hde (j : Fin n) := hd j
      simp only [supportedPullback, indicator_of_mem hpchart, Function.comp_apply] at hde
      simp_rw [hde]
      exact (metricLaplacian_cutoff_extended_operator g e a σ β hσ hsσ hβ hcβ hsβ
        hβσ (v k) (hv k) (chartCoordinates e a p)).symm
    · have hde (j : Fin n) : D j k p = 0 := by
        simpa only [supportedPullback, indicator_of_notMem hpchart] using hd j
      simp only [supportedPullback, indicator_of_notMem hpchart, hde,
        Finset.sum_const_zero, zero_add]
  · have hsum := tendsto_finsetSum Finset.univ (fun j _ => hDlim j)
    have hval := L.continuous.continuousAt.tendsto.comp (mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 w)
    have ht := (hPlim.add hsum).add hval
    convert! ht using 1
    simp only [cutoffLowerOrderCLM, add_apply,
      sum_apply, ContinuousLinearMap.comp_apply]
    simp only [add_assoc]
    rfl

end NumStability.Geometry.Manifold.RiemannianCutoffLaplacianLimit

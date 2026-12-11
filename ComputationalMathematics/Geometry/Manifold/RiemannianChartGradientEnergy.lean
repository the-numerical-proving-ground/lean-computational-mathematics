import ComputationalMathematics.Geometry.Manifold.FiniteModelChartEllipticity
import ComputationalMathematics.Geometry.Manifold.RiemannianNormalizedChartTransport
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldHilbert

/-!
# Actual intrinsic gradient energy transported to compact coordinates

Actual gradient readout and actual metric
pairing identify density times intrinsic squared gradient with the literal
coordinate divergence-form quadratic. Genuine zero germs give energy support
and eliminate the coordinate complement of the compact set. Actual normalized
measure transport and actual compact ellipticity derive a uniform chart energy
constant BEFORE any smooth scalar is chosen. Ordinary support containment is
geometric input; no energy/PDE/H1/Poincare/comparison conclusion is supplied.
The original model/Pi/tangent norms, finite0 and unoriented density are retained.
This is the missing geometric per-patch energy comparison, not yet a completed
energy lift or a global graph-core statement.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.RiemannianChartGradientEnergy

open BasisChartCoordinates BasisChartDifferentialTransport FiniteModelRiemannianGradient
open FiniteModelChartEllipticity RiemannianNormalizedChartTransport
open RiemannianSmoothFieldHilbert RiemannianVolumeMass RiemannianVolumeGluing
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [CompactSpace M]
  [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The squared `g`-length of the gradient `globalGradient g f` at `p`. -/
def gradientEnergy (f : M → ℝ) (p : M) : ℝ :=
  g.inner p (globalGradient g f p) (globalGradient g f p)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
omit [FiniteDimensional ℝ E] in
private theorem coordinate_contDiffOn (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a f) (basisChartTarget e a) := by
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he (fun _ hz => hz)
  exact (hf.comp_contMDiffOn hi).contDiffOn

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem energy_continuous (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) : Continuous (gradientEnergy g f) := by
  let V : SmoothTangentField (𝓘(ℝ, E)) M :=
    ⟨globalGradient g f, globalGradient_contMDiff g f hf⟩
  exact (metricPairing_contMDiff g V V).continuous

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem energy_zero_of_zero_germ (f : M → ℝ) (p : M)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hz : f =ᶠ[𝓝 p] 0) :
    gradientEnergy g f p = 0 := by
  have hd : mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p = 0 :=
    hz.mfderiv_eq.trans (mfderiv_const (M := M) (c := (0 : ℝ)) (x := p))
  have hp := globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp))
    (globalGradient g f p)
  simpa only [gradientEnergy, hd, zero_apply, id_eq] using! hp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem energy_support (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    tsupport (gradientEnergy g f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  by_contra hn
  exact hp (energy_zero_of_zero_germ g f p hf (notMem_tsupport_iff_eventuallyEq.mp hn))

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
/-- Genuine original-model gradient/metric atlas identities give the actual
weighted coordinate quadratic; there is no independent energy profile. -/
theorem density_gradientEnergy_eq_quadratic (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e a) :
    metricDensity (basisCoordinateMetric g e a) z * gradientEnergy g f (basisInverseChart e a z) =
      metricQuadratic (basisCoordinateMetric g e a) z
        (differentialCoordinates (basisCoordinateFunction e a f) z) := by
  let p := basisInverseChart e a z
  let G := basisCoordinateMetric g e a
  let ψ := basisCoordinateFunction e a f
  have hp : p ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hcoord : e.equivFunL ((chartAt E a) p) = z := by
    simp only [p, basisInverseChart, Function.comp_apply, (chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  have hr := globalGradient_basisReadout g e a p hp f ((hf p).mdifferentiableAt (by simp))
  rw [hcoord] at hr
  have hm := metric_pairing_basisCoordinates g e a p hp
    (globalGradient g f p) (globalGradient g f p)
  rw [hr, hcoord] at hm
  have hpG := metricGradient_pairing G ψ z (metricGradient G ψ z)
    (basisCoordinateMetric_posDef g e a z hz)
  have hd := differentialCoordinates_pairing ψ z (metricGradient G ψ z)
  calc
    _ = metricDensity G z * fderiv ℝ ψ z (metricGradient G ψ z) := by rw [gradientEnergy, hm, hpG]
    _ = metricDensity G z * (differentialCoordinates ψ z ⬝ᵥ metricGradient G ψ z) :=
      congrArg (fun r : ℝ => metricDensity G z * r) hd.symm
    _ = _ := by
      rw [metricQuadratic, ellipticMatrix_mul_differential]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [Nonempty M] in
omit [FiniteDimensional ℝ E] in
private theorem differential_continuousOn (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContinuousOn (differentialCoordinates (basisCoordinateFunction e a f)) (basisChartTarget e a) := by
  have hd := (coordinate_contDiffOn e a f hf).continuousOn_fderiv_of_isOpen
    (basisChartTarget_isOpen e a) (by simp)
  exact continuousOn_pi.mpr (fun i => hd.clm_apply continuousOn_const)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [Nonempty M] in
/-- A true compact subchart supplies a uniform actual intrinsic gradient
energy comparison. The constant is independent of f. All measurability and
integrability used in the comparison are derived from actual smoothness and
compactness, rather than supplied as an estimate or PDE assumption. -/
theorem exists_chart_gradient_energy_bound (e : Module.Basis (Fin n) ℝ E) (a : M)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKT : K ⊆ basisChartTarget e a) :
    ∃ C ≥ (0 : ℝ), ∀ f : M → ℝ,
      ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f →
      tsupport f ⊆ (chartAt E a).source →
      (∀ p ∈ tsupport f, e.equivFunL ((chartAt E a) p) ∈ K) →
      (∫ p, gradientEnergy g f p ∂normalizedChartVolume g e) ≤
        C * ∫ z in K, ‖differentialCoordinates (basisCoordinateFunction e a f) z‖ ^ 2
          ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
  obtain ⟨c, D, hc, hD, hbounds⟩ := actual_basisChart_ellipticity g e a K hK hKT
  let q := ((selectedChartVolume g e).real univ)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1).trans hD
  refine ⟨q * D, mul_nonneg hq hD0, fun f hf hs hcoords => ?_⟩
  let T := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  let ψ := basisCoordinateFunction e a f
  let Q := fun z => metricQuadratic G z (differentialCoordinates ψ z)
  have hT := basisChartTarget_isOpen e a
  have hdf := differential_continuousOn e a f hf
  have hA := (ellipticMatrix_contDiffOn G T
    (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a)).continuousOn
  have hQ : ContinuousOn Q T := by
    change ContinuousOn (fun z => ∑ i : Fin n, differentialCoordinates ψ z i *
      ∑ j : Fin n, ellipticMatrix G z i j * differentialCoordinates ψ z j) T
    apply continuousOn_finsetSum Finset.univ
    intro i _
    apply (continuousOn_pi.mp hdf i).mul
    apply continuousOn_finsetSum Finset.univ
    intro j _
    exact ((continuousOn_pi.mp (continuousOn_pi.mp hA i) j).mul (continuousOn_pi.mp hdf j))
  have hiQ : IntegrableOn Q K (Pi.basisFun ℝ (Fin n)).addHaar :=
    (hQ.mono hKT).integrableOn_compact hK
  have hiD : IntegrableOn (fun z => ‖differentialCoordinates ψ z‖ ^ 2) K
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    ((hdf.mono hKT).norm.pow 2).integrableOn_compact hK
  have houtside (z : Fin n → ℝ) (hz : z ∈ T) (hk : z ∉ K) : Q z = 0 := by
    have hzero : ψ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hT.mem_nhds hz, hK.isClosed.isOpen_compl.mem_nhds hk] with y hy hky
      have hp : basisInverseChart e a y ∈ (chartAt E a).source := (chartAt E a).map_target hy
      have hcoord : e.equivFunL ((chartAt E a) (basisInverseChart e a y)) = y := by
        simp only [basisInverseChart, Function.comp_apply, (chartAt E a).right_inv hy, e.equivFunL.apply_symm_apply]
      change f (basisInverseChart e a y) = 0
      by_contra hne
      have hm := hcoords (basisInverseChart e a y) (subset_tsupport f hne)
      rw [hcoord] at hm
      exact hky hm
    have hd : fderiv ℝ ψ z = 0 := hzero.fderiv_eq.trans (by simp)
    change metricQuadratic G z (differentialCoordinates ψ z) = 0
    have hdc : differentialCoordinates ψ z = 0 := by
      ext i
      change fderiv ℝ ψ z (Pi.single i 1) = 0
      rw [hd, zero_apply]
    rw [hdc, metricQuadratic, Matrix.mulVec_zero, dotProduct_zero]
  have hcoordint :
      (∫ z in T, metricDensity G z * gradientEnergy g f (basisInverseChart e a z)
        ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
      ∫ z in K, Q z ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
    calc
      _ = ∫ z in T, K.indicator Q z ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hT.measurableSet] with z hz
        rw [density_gradientEnergy_eq_quadratic g e a f hf z hz]
        by_cases hk : z ∈ K
        · exact (indicator_of_mem hk Q).symm
        · rw [indicator_of_notMem hk]
          exact houtside z hz hk
      _ = _ := by rw [integral_indicator hK.measurableSet, Measure.restrict_restrict_of_subset hKT]
  calc
    _ = q * ∫ z in K, Q z ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
      rw [integral_normalizedVolume_of_tsupport_subset_basis g e a (gradientEnergy g f)
        (energy_continuous g f hf) ((energy_support g f hf).trans hs)]
      change q * (∫ z, gradientEnergy g f (basisInverseChart e a z)
        ∂localCoordinateMeasure (Pi.basisFun ℝ (Fin n)) T (metricDensity G)) =
          q * ∫ z in K, Q z ∂(Pi.basisFun ℝ (Fin n)).addHaar
      rw [integral_localCoordinateMeasure (Pi.basisFun ℝ (Fin n)) T hT
        (metricDensity G) (fun z => gradientEnergy g f (basisInverseChart e a z))
        (sqrt_det_contDiffOn G T (basisCoordinateMetric_contDiffOn g e a)
          (basisCoordinateMetric_posDef g e a)).continuousOn
        (fun _ _ => Real.sqrt_nonneg _), hcoordint]
    _ ≤ q * (D * ∫ z in K, ‖differentialCoordinates ψ z‖ ^ 2
        ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
      apply mul_le_mul_of_nonneg_left _ hq
      rw [← integral_const_mul]
      apply integral_mono_ae hiQ (hiD.const_mul D)
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      exact ((hbounds z hz).2.2.2.2 (differentialCoordinates ψ z)).2
    _ = _ := by ring

end NumStability.Geometry.Manifold.RiemannianChartGradientEnergy

import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianL2
import ComputationalMathematics.Geometry.Manifold.FiniteBasisChartMeasure
import ComputationalMathematics.Geometry.Manifold.FiniteModelDivergencePartition
import ComputationalMathematics.Analysis.Geometry.CoordinateLaplacianGreen

/-!
# Compact chart tests and the shifted weak coordinate equation

Compactly supported coordinate tests extend by zero to genuine smooth global
tests through the actual chart. The coordinate flux is the square-root Gram
determinant times the inverse Gram matrix applied to the test differential;
its divergence is the density times the geometric Laplacian.

Actual chart measure transport converts annihilation of the shifted smooth
Laplacian range into the integrable divergence-form coordinate test equation.
The L2 class and normalized Riemannian volume are the original ones throughout.
The results apply in every finite dimension and use unoriented metric volume.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal

namespace NumStability.Geometry.Manifold.RiemannianChartWeakEquation

open BasisChartCoordinates BasisChartDifferentialTransport FiniteBasisChartMeasure
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian FiniteModelDivergencePartition
open RiemannianVolumeGluing RiemannianVolumeMass SmoothScalarDensity
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open FiniteModelNormalizedLaplacian
open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP

section CoordinateFlux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The genuine density-weighted metric gradient in standard finite coordinates. -/
def metricFlux (G : CoordinateVector ι → Matrix ι ι ℝ)
    (ψ : CoordinateVector ι → ℝ) (z : CoordinateVector ι) : CoordinateVector ι :=
  metricDensity G z • metricGradient G ψ z

/-- The actual coefficients are sqrt(det G) times the actual inverse Gram entries. -/
theorem metricFlux_apply (G : CoordinateVector ι → Matrix ι ι ℝ)
    (ψ : CoordinateVector ι → ℝ) (z : CoordinateVector ι) (i : ι) :
    metricFlux G ψ z i =
      ∑ j, (metricDensity G z * (G z)⁻¹ i j) * fderiv ℝ ψ z (Pi.single j 1) := by
  change metricDensity G z * (∑ j, (G z)⁻¹ i j * fderiv ℝ ψ z (Pi.single j 1)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  exact (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual local Gram smoothness and positivity give the true divergence-form Laplacian. -/
theorem density_mul_metricLaplacian
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ z ∈ S, (G z).PosDef)
    (ψ : CoordinateVector ι → ℝ) (hψ : ContDiffOn ℝ ∞ ψ S)
    (z : CoordinateVector ι) (hz : z ∈ S) :
    metricDensity G z * metricLaplacian G ψ z = divergence (metricFlux G ψ) z := by
  have hgrad := metricGradient_contDiffOn G ψ S hS hG hψ hpos
  have hGdiff : DifferentiableAt ℝ G z :=
    (hG.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hVdiff : DifferentiableAt ℝ (metricGradient G ψ) z :=
    (hgrad.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hsymm : ∀ᶠ y in 𝓝 z, (G y).IsSymm := by
    filter_upwards [hS.mem_nhds hz] with y hy
    change (G y).transpose = G y
    have h := (hpos y hy).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have he := covariantDivergence_eq_weightedDivergence G (metricGradient G ψ) z
    hGdiff hVdiff (hpos z hz) hsymm
  have hρ : 0 < metricDensity G z := Real.sqrt_pos.mpr (hpos z hz).det_pos
  change metricDensity G z * covariantDivergence G (metricGradient G ψ) z = _
  rw [he]
  change metricDensity G z * ((metricDensity G z)⁻¹ * divergence (metricFlux G ψ) z) = _
  rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

end CoordinateFlux

section Globalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual zero extension, never the raw chart composite outside its true source. -/
def globalChartTest (e : Module.Basis ι ℝ E) (a : M) (ψ : (ι → ℝ) → ℝ) : M → ℝ :=
  (chartAt E a).source.indicator (fun p => ψ (e.equivFunL ((chartAt E a) p)))

omit [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
private theorem globalChartTest_of_mem (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (p : M) (hp : p ∈ (chartAt E a).source) :
    globalChartTest e a ψ p = ψ (e.equivFunL ((chartAt E a) p)) :=
  indicator_of_mem hp _

omit [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
private theorem inverseImageSupport_compact (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) :
    IsCompact (basisInverseChart e a '' tsupport ψ) := by
  apply hcomp.image_of_continuousOn
  exact (chartAt E a).symm.continuousOn.comp
    e.equivFunL.symm.continuous.continuousOn (fun z hz => hsub hz)

omit [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
private theorem globalChartTest_support_image (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) :
    tsupport (globalChartTest e a ψ) ⊆ basisInverseChart e a '' tsupport ψ := by
  apply closure_minimal _ (inverseImageSupport_compact e a ψ hcomp hsub).isClosed
  intro p hp
  change globalChartTest e a ψ p ≠ 0 at hp
  by_cases hps : p ∈ (chartAt E a).source
  · have hψp : ψ (e.equivFunL ((chartAt E a) p)) ≠ 0 := by
      simpa only [globalChartTest, indicator_of_mem hps] using hp
    refine ⟨e.equivFunL ((chartAt E a) p), subset_tsupport ψ hψp, ?_⟩
    change (chartAt E a).symm (e.equivFunL.symm (e.equivFunL ((chartAt E a) p))) = p
    rw [e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hps]
  · exact (hp (by simp only [globalChartTest, indicator_of_notMem hps])).elim

omit [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
/-- Actual compact inverse image support lies strictly inside the genuine chart source. -/
theorem globalChartTest_tsupport_subset (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) :
    tsupport (globalChartTest e a ψ) ⊆ (chartAt E a).source := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := globalChartTest_support_image e a ψ hcomp hsub hp
  exact (chartAt E a).map_target (hsub hz)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- True zero germs off the compact support give a genuine global smooth test, with no extension premise. -/
theorem globalChartTest_contMDiff_compact (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (globalChartTest e a ψ) ∧
      HasCompactSupport (globalChartTest e a ψ) := by
  have hraw : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : M => ψ (e.equivFunL ((chartAt E a) p))) (chartAt E a).source :=
    (hψ.contMDiff.comp e.equivFunL.contDiff.contMDiff).comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := a))
  have hlocal : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (globalChartTest e a ψ) (chartAt E a).source :=
    hraw.congr (fun p hp => globalChartTest_of_mem e a ψ p hp)
  refine ⟨?_, (inverseImageSupport_compact e a ψ hcomp hsub).of_isClosed_subset
    (isClosed_tsupport _) (globalChartTest_support_image e a ψ hcomp hsub)⟩
  intro p
  by_cases hp : p ∈ (chartAt E a).source
  · exact (hlocal p hp).contMDiffAt ((chartAt E a).open_source.mem_nhds hp)
  · have hn : p ∉ tsupport (globalChartTest e a ψ) :=
      fun h => hp (globalChartTest_tsupport_subset e a ψ hcomp hsub h)
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
/-- On the actual chart target the globalized test is exactly the original coordinate test. -/
theorem basisCoordinateFunction_globalChartTest (e : Module.Basis ι ℝ E) (a : M)
    (ψ : (ι → ℝ) → ℝ) (z : ι → ℝ) (hz : z ∈ basisChartTarget e a) :
    basisCoordinateFunction e a (globalChartTest e a ψ) z = ψ z := by
  change globalChartTest e a ψ (basisInverseChart e a z) = ψ z
  rw [globalChartTest_of_mem e a ψ (basisInverseChart e a z) ((chartAt E a).map_target hz)]
  change ψ (e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z)))) = ψ z
  rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]

end Globalization

section MeasureTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem inverseChart_measurable (a : M) :
    AEMeasurable (basisInverseChart e a)
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hi : AEMeasurable e.equivFunL.symm
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) :=
    e.equivFunL.symm.continuous.measurable.aemeasurable
  have ho : AEMeasurable (chartAt E a).symm
      (Measure.map e.equivFunL.symm
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a))) := by
    rw [coordinateMeasure_basis_map]
    exact RiemannianVolumeGluing.inverseChart_aemeasurable g e a
  exact ho.comp_aemeasurable hi

omit [T2Space M] [Nonempty M] in
private theorem localChartMeasure_eq_restrict (a : M) :
    localChartMeasure g e a = (selectedChartVolume g e).restrict (chartAt E a).source := by
  have hs : (localChartMeasure g e a).restrict (chartAt E a).source = localChartMeasure g e a :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (localChartMeasure_compl_source g e a))
  exact ((chartVolume_restrict_chart g e (selectedChartCover (E := E) (M := M)) a).trans hs).symm

omit [T2Space M] in
private theorem selectedVolume_eq_mass_smul_normalized :
    selectedChartVolume g e = (selectedChartVolume g e univ) • normalizedChartVolume g e := by
  obtain ⟨hp, hf⟩ := selected_mass_pos_finite g e
  rw [normalizedChartVolume, smul_smul, ENNReal.mul_inv_cancel hp.ne' hf.ne, one_smul]

omit [T2Space M] in
/-- The actual inverse-chart representative is genuinely L2 for the actual density measure; normalization and restriction are derived. -/
theorem coordinateRepresentative_memLp (a : M) (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    MemLp (fun z => w (basisInverseChart e a z)) 2
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hw : MemLp w 2 (selectedChartVolume g e) := by
    rw [selectedVolume_eq_mass_smul_normalized g e]
    exact (Lp.memLp w).smul_measure (selected_mass_pos_finite g e).2.ne
  have hl : MemLp w 2 (localChartMeasure g e a) := by
    rw [localChartMeasure_eq_restrict]
    exact MemLp.mono_measure Measure.restrict_le_self hw
  rw [localChartMeasure_eq_basisMap] at hl
  exact hl.comp_of_map (inverseChart_measurable g e a)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [Nonempty M] in
private theorem integral_chart_supported (a : M) (F : M → ℝ)
    (hF : StronglyMeasurable F) (hz : ∀ p, p ∉ (chartAt E a).source → F p = 0) :
    (∫ p, F p ∂selectedChartVolume g e) =
      ∫ z, F (basisInverseChart e a z)
        ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  calc
    _ = ∫ p in (chartAt E a).source, F p ∂selectedChartVolume g e :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p, F p ∂localChartMeasure g e a := by rw [← localChartMeasure_eq_restrict]
    _ = _ := by
      rw [localChartMeasure_eq_basisMap]
      exact integral_map (inverseChart_measurable g e a) hF.aestronglyMeasurable

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] [DecidableEq ι] in
private theorem globalGradient_zero_off_support (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) (hp : p ∉ tsupport f) :
    globalGradient g f p = 0 := by
  have hz : f =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hd : (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) = 0 := by
    rw [hz.mfderiv_eq]
    exact mfderiv_const (M := M) (c := (0 : ℝ)) (x := p)
  have he := globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp))
    (globalGradient g f p)
  rw [hd] at he
  change g.inner p (globalGradient g f p) (globalGradient g f p) = 0 at he
  by_contra hn
  exact (ne_of_gt (g.pos p (globalGradient g f p) hn)) he

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] [DecidableEq ι] in
private theorem globalLaplacian_support_subset (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    tsupport (globalLaplacian g f) ⊆ tsupport f := by
  have hgrad : tsupport (fun p => (globalGradient g f p : E)) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro p hp
    by_contra hn
    exact hp (globalGradient_zero_off_support g f hf p hn)
  exact (globalDivergence_tsupport_subset g (globalGradient g f)
    (globalGradient_contMDiff g f hf)).trans hgrad

private theorem metricLaplacian_congr_germ
    (G : CoordinateVector ι → Matrix ι ι ℝ) (ψ χ : CoordinateVector ι → ℝ)
    (z : CoordinateVector ι) (he : ψ =ᶠ[𝓝 z] χ) :
    metricLaplacian G ψ z = metricLaplacian G χ z := by
  have hgrad : metricGradient G ψ =ᶠ[𝓝 z] metricGradient G χ := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr he] with y hy
    have hdiff : NumStability.Analysis.Geometry.CoordinateMetricGradient.differentialCoordinates ψ y =
        NumStability.Analysis.Geometry.CoordinateMetricGradient.differentialCoordinates χ y := by
      funext i
      change fderiv ℝ ψ y (Pi.single i 1) = fderiv ℝ χ y (Pi.single i 1)
      rw [hy.fderiv_eq]
    exact congrArg (fun q => (G y)⁻¹ *ᵥ q) hdiff
  change covariantDivergence G (metricGradient G ψ) z = covariantDivergence G (metricGradient G χ) z
  unfold covariantDivergence covariantEndomorphism
  rw [hgrad.fderiv_eq, hgrad.self_of_nhds]

set_option backward.isDefEq.respectTransparency false in
omit [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
private theorem globalized_laplacian_coordinate (a : M) (ψ : (ι → ℝ) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) :
    globalLaplacian g (globalChartTest e a ψ) (basisInverseChart e a z) =
      metricLaplacian (basisCoordinateMetric g e a) ψ z := by
  have hf := (globalChartTest_contMDiff_compact e a ψ hψ hcomp hsub).1
  have he := globalLaplacian_eq_basisChart g e a (basisInverseChart e a z)
    ((chartAt E a).map_target hz) (globalChartTest e a ψ) hf
  have hchart : e.equivFunL ((chartAt E a) (basisInverseChart e a z)) = z := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  rw [hchart] at he
  refine he.trans (metricLaplacian_congr_germ _ _ _ z ?_)
  filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with y hy
  exact basisCoordinateFunction_globalChartTest e a ψ y hy

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem annihilator_integral (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0)
    (f : scalarAlgebra (E := E) (M := M)) :
    Integrable (fun p => w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p))
      (selectedChartVolume g e) ∧
      (∫ p, w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p)
        ∂selectedChartVolume g e) = 0 := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  let x : Lp ℝ 2 (normalizedChartVolume g e) :=
    smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)
  have hx : x =ᵐ[normalizedChartVolume g e]
      fun p => (f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p := by
    filter_upwards [Lp.coeFn_sub (smoothInclusion g e f)
      (smoothInclusion g e (smoothLaplacian g f)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (normalizedChartVolume g e) (f : C(M, ℝ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (normalizedChartVolume g e) (smoothLaplacian g f : C(M, ℝ))]
      with p hsub hf hL
    have hfp : smoothInclusion g e f p = (f : M → ℝ) p := hf
    have hLp : smoothInclusion g e (smoothLaplacian g f) p =
        globalLaplacian g (f : M → ℝ) p := hL
    exact hsub.trans (congrArg₂ (fun r s : ℝ => r - s) hfp hLp)
  have hI : Integrable (fun p => w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p))
      (normalizedChartVolume g e) := by
    apply (L2.integrable_inner w x).congr
    filter_upwards [hx] with p hp
    change x p * w p = w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p)
    rw [hp, mul_comm]
  have hzero : (∫ p, w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p)
      ∂normalizedChartVolume g e) = 0 := by
    have h := hw f
    rw [L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hx] with p hp
    change w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p) = x p * w p
    rw [hp, mul_comm]
  refine ⟨(normalized_integrable_iff g e _).mp hI, ?_⟩
  rw [normalized_integral_eq_mass_inv_mul] at hzero
  have hc : 0 < (((selectedChartVolume g e) univ)⁻¹).toReal := by
    obtain ⟨hp, hf⟩ := selected_mass_pos_finite g e
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hf.ne) (ENNReal.inv_ne_top.mpr hp.ne')
  exact (mul_eq_zero.mp hzero).resolve_left hc.ne'

set_option backward.isDefEq.respectTransparency false in
/-- The literal compact chart test obeys the genuine density-weighted divergence-form equation, with true integrability and no weak-PDE premise. -/
theorem annihilator_chart_test_equation (a : M)
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0)
    (ψ : (ι → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcomp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ basisChartTarget e a) :
    IntegrableOn (fun z => w (basisInverseChart e a z) *
      (metricDensity (basisCoordinateMetric g e a) z * ψ z -
        divergence (metricFlux (basisCoordinateMetric g e a) ψ) z))
      (basisChartTarget e a) (Pi.basisFun ℝ ι).addHaar ∧
      (∫ z in basisChartTarget e a, w (basisInverseChart e a z) *
        (metricDensity (basisCoordinateMetric g e a) z * ψ z -
          divergence (metricFlux (basisCoordinateMetric g e a) ψ) z)
        ∂(Pi.basisFun ℝ ι).addHaar) = 0 := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  let ν := metricCoordinateMeasure G S
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hpos : ∀ z ∈ S, (G z).PosDef := basisCoordinateMetric_posDef g e a
  have hρ : ContinuousOn (metricDensity G) S := (sqrt_det_contDiffOn G S hG hpos).continuousOn
  have hρpos : ∀ z ∈ S, 0 < metricDensity G z :=
    fun z hz => Real.sqrt_pos.mpr (hpos z hz).det_pos
  obtain ⟨hf, _⟩ := globalChartTest_contMDiff_compact e a ψ hψ hcomp hsub
  let f : scalarAlgebra (E := E) (M := M) := ⟨⟨globalChartTest e a ψ, hf.continuous⟩, hf⟩
  let F : M → ℝ := fun p => w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p)
  obtain ⟨hFI, hF0⟩ := annihilator_integral g e w hw f
  change Integrable F (selectedChartVolume g e) at hFI
  change (∫ p, F p ∂selectedChartVolume g e) = 0 at hF0
  have hFs : StronglyMeasurable F :=
    (Lp.stronglyMeasurable w).mul
      (hf.continuous.sub (globalLaplacian_contMDiff g (f : M → ℝ) f.property).continuous).stronglyMeasurable
  have hsupport := globalChartTest_tsupport_subset e a ψ hcomp hsub
  have hLsupport := globalLaplacian_support_subset g (f : M → ℝ) f.property
  have hz : ∀ p, p ∉ (chartAt E a).source → F p = 0 := by
    intro p hp
    have hn : p ∉ tsupport (f : M → ℝ) := fun h => hp (hsupport h)
    have hf0 : (f : M → ℝ) p = 0 := by
      by_contra h
      exact hn (subset_tsupport _ h)
    have hL0 : globalLaplacian g (f : M → ℝ) p = 0 := by
      by_contra h
      exact hn (hLsupport (subset_tsupport _ h))
    change w p * ((f : M → ℝ) p - globalLaplacian g (f : M → ℝ) p) = 0
    rw [hf0, hL0, sub_self, mul_zero]
  have hFl : Integrable F (localChartMeasure g e a) := by
    rw [localChartMeasure_eq_restrict]
    exact hFI.mono_measure Measure.restrict_le_self
  rw [localChartMeasure_eq_basisMap] at hFl
  have hFc : Integrable (fun z => F (basisInverseChart e a z)) ν :=
    hFl.comp_aemeasurable (inverseChart_measurable g e a)
  have hFc0 : (∫ z, F (basisInverseChart e a z) ∂ν) = 0 := by
    rw [← integral_chart_supported g e a F hFs hz]
    exact hF0
  have hνS : ∀ᵐ z ∂ν, z ∈ S :=
    (withDensity_absolutelyContinuous ((Pi.basisFun ℝ ι).addHaar.restrict S)
      (fun z => ENNReal.ofReal (metricDensity G z))).ae_le (ae_restrict_mem hS.measurableSet)
  have he : (fun z => F (basisInverseChart e a z)) =ᵐ[ν]
      fun z => w (basisInverseChart e a z) * (ψ z - metricLaplacian G ψ z) := by
    filter_upwards [hνS] with z hz
    change w (basisInverseChart e a z) *
      (globalChartTest e a ψ (basisInverseChart e a z) -
        globalLaplacian g (globalChartTest e a ψ) (basisInverseChart e a z)) = _
    rw [globalized_laplacian_coordinate g e a ψ hψ hcomp hsub z hz]
    have hv : globalChartTest e a ψ (basisInverseChart e a z) = ψ z :=
      basisCoordinateFunction_globalChartTest e a ψ z hz
    rw [hv]
  have hPI : Integrable (fun z => w (basisInverseChart e a z) *
      (ψ z - metricLaplacian G ψ z)) ν := hFc.congr he
  have hP0 : (∫ z, w (basisInverseChart e a z) * (ψ z - metricLaplacian G ψ z) ∂ν) = 0 :=
    (integral_congr_ae he).symm.trans hFc0
  have hWI : IntegrableOn (fun z => metricDensity G z *
      (w (basisInverseChart e a z) * (ψ z - metricLaplacian G ψ z))) S
      (Pi.basisFun ℝ ι).addHaar :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ ι) S hS (metricDensity G) _
      hρ (fun z hz => (hρpos z hz).le)).mp hPI
  have hW0 : (∫ z in S, metricDensity G z *
      (w (basisInverseChart e a z) * (ψ z - metricLaplacian G ψ z))
      ∂(Pi.basisFun ℝ ι).addHaar) = 0 := by
    rw [← integral_localCoordinateMeasure (Pi.basisFun ℝ ι) S hS (metricDensity G) _
      hρ (fun z hz => (hρpos z hz).le)]
    exact hP0
  have hform : (fun z => metricDensity G z *
      (w (basisInverseChart e a z) * (ψ z - metricLaplacian G ψ z))) =ᵐ[
        (Pi.basisFun ℝ ι).addHaar.restrict S]
      fun z => w (basisInverseChart e a z) *
        (metricDensity G z * ψ z - divergence (metricFlux G ψ) z) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    have hD := density_mul_metricLaplacian G S hS hG hpos ψ hψ.contDiffOn z hz
    rw [← hD]
    ring
  exact ⟨hWI.congr hform, (integral_congr_ae hform).symm.trans hW0⟩

end MeasureTransport
end NumStability.Geometry.Manifold.RiemannianChartWeakEquation

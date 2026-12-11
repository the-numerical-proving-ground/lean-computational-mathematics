import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianClosedGraph
import ComputationalMathematics.Geometry.Manifold.RiemannianChartWeakEquation
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyCoordinateWeakGradient
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient

/-!
# Actual closed-graph chart tests and the same energy-coordinate input

The literal actual closed smooth-Laplacian graph pair (u,z) constructs the
energy vector I*(u-z), with actual inclusion u and genuine weak energy pairing.
Actual graph symmetry, genuine compact supported chart globalization and the
actual density/pushforward formula derive the inhomogeneous coordinate test
identity integral u div(rho G^{-1} Dpsi)=integral rho z psi. Both Haar
integrability conclusions are proved, not supplied. The actual completion
readouts then give weak coordinate derivatives of chi times the SAME u.

This closes the missing general graph-test transport interface: the existing
canonical chart theorem only handles shifted annihilators. It does NOT yet
assert the first-order cutoff RHS formula, bounded graph-core approximation,
reciprocal/Fisher closure, LSI or concentration. The remaining cutoff product
IBP must be proved using these actual graph/readout identities. No weak PDE,
H1, regularity, integrability or desired convergence profile is a premise.
Original E/Pi/Haar/Lp/energy norms, all finite n including zero, arbitrary
curvature, disconnected and nonorientable geometry are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianGraphChartTestEquation

open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianLaplacianSmoothLinear RiemannianEnergyHilbert RiemannianResolvent
open RiemannianLaplacianGraphClosure RiemannianCompletedGradient
open RiemannianEnergyCoordinateWeakGradient RiemannianChartWeakEquation
open RiemannianVolumeGluing RiemannianVolumeMass FiniteBasisChartMeasure
open FiniteModelNormalizedLaplacian
open BasisChartCoordinates BasisChartDifferentialTransport FiniteModelRiemannianGradient
open FiniteModelRiemannianLaplacian FiniteModelDivergencePartition
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance normalizedProbability : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e
local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The literal adjoint lift of the actual graph difference, with no choice
of a domain representative and no supplied energy-domain property. -/
def graphEnergyLift (u z : Lp ℝ 2 (normalizedChartVolume g e)) : energyHilbert g e :=
  (energyInclusion g e).adjoint (u - z)

/-- Actual resolvent graph closure gives the SAME inclusion u; actual Hilbert
adjoint and completed-gradient identities give its weak energy pairing. -/
theorem graphEnergyLift_data (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    energyInclusion g e (graphEnergyLift g e u z) = u ∧
    ∀ V : energyHilbert g e,
      inner ℝ (completedGradient g e (graphEnergyLift g e u z)) (completedGradient g e V) =
        -inner ℝ z (energyInclusion g e V) := by
  have hR : metricResolvent g e (u - z) = u :=
    RiemannianLaplacianGraphClosure.closedGraph_resolvent_identity
      (E := E) (M := M) (ι := Fin n) g e (z := (u, z)) hgraph
  have hi : energyInclusion g e (graphEnergyLift g e u z) = u := by
    simpa only [graphEnergyLift, RiemannianResolvent.metricResolvent,
      NumStability.Analysis.InnerProductSpace.DirichletResolvent.resolvent,
      RiemannianEnergyHilbert.energyInclusion, ContinuousLinearMap.comp_apply] using hR
  refine ⟨hi, ?_⟩
  intro V
  have hp : inner ℝ (graphEnergyLift g e u z) V =
      inner ℝ (u - z) (energyInclusion g e V) := by
    exact ContinuousLinearMap.adjoint_inner_left (energyInclusion g e) V (u - z)
  rw [completedGradient_inner, hi, hp, inner_sub_left]
  ring

private theorem graph_smooth_test_pair (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (f : scalarAlgebra (E := E) (M := M)) :
    inner ℝ u (smoothInclusion g e (smoothLaplacian g f)) =
      inner ℝ z (smoothInclusion g e f) := by
  have h := closedGraph_pairing (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
    (laplacianOnL2Domain_symmetric g e) hgraph
    ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩
  rw [laplacianOnL2Domain_apply] at h
  exact h.symm

omit [T2Space M] in
private theorem smoothInclusion_readout (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f := (f : C(M, ℝ)))

omit [T2Space M] in
private theorem smooth_pair_integral (w : Lp ℝ 2 (normalizedChartVolume g e))
    (f : scalarAlgebra (E := E) (M := M)) :
    Integrable (fun p => w p * (f : M → ℝ) p) (normalizedChartVolume g e) ∧
      inner ℝ w (smoothInclusion g e f) =
        ∫ p, w p * (f : M → ℝ) p ∂normalizedChartVolume g e := by
  have hi := L2.integrable_inner (𝕜 := ℝ) w (smoothInclusion g e f)
  have he : (fun p => inner ℝ (w p) (smoothInclusion g e f p)) =ᵐ[
      normalizedChartVolume g e] fun p => w p * (f : M → ℝ) p := by
    filter_upwards [smoothInclusion_readout g e f] with p hp
    change smoothInclusion g e f p * w p = w p * (f : M → ℝ) p
    rw [hp, mul_comm]
  refine ⟨hi.congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he

private theorem selected_graph_test_pair (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (f : scalarAlgebra (E := E) (M := M)) :
    Integrable (fun p => u p * globalLaplacian g (f : M → ℝ) p) (selectedChartVolume g e) ∧
    Integrable (fun p => z p * (f : M → ℝ) p) (selectedChartVolume g e) ∧
    (∫ p, u p * globalLaplacian g (f : M → ℝ) p ∂selectedChartVolume g e) =
      ∫ p, z p * (f : M → ℝ) p ∂selectedChartVolume g e := by
  obtain ⟨hL, heL⟩ := smooth_pair_integral g e u (smoothLaplacian g f)
  obtain ⟨hR, heR⟩ := smooth_pair_integral g e z f
  have hLn : Integrable (fun p => u p * globalLaplacian g (f : M → ℝ) p)
      (normalizedChartVolume g e) := hL
  have hLs : Integrable (fun p => u p * globalLaplacian g (f : M → ℝ) p)
      (selectedChartVolume g e) :=
    (FiniteModelNormalizedLaplacian.normalized_integrable_iff g e _).mp hLn
  have hRs : Integrable (fun p => z p * (f : M → ℝ) p) (selectedChartVolume g e) :=
    (FiniteModelNormalizedLaplacian.normalized_integrable_iff g e _).mp hR
  have hp := graph_smooth_test_pair g e u z hgraph f
  rw [heL, heR] at hp
  have hn : (∫ p, (u p * globalLaplacian g (f : M → ℝ) p) -
      (z p * (f : M → ℝ) p) ∂normalizedChartVolume g e) = 0 := by
    rw [integral_sub hLn hR]
    exact sub_eq_zero.mpr hp
  rw [FiniteModelNormalizedLaplacian.normalized_integral_eq_mass_inv_mul] at hn
  have hc : 0 < (((selectedChartVolume g e) univ)⁻¹).toReal := by
    obtain ⟨hpos, hfinite⟩ := FiniteModelNormalizedLaplacian.selected_mass_pos_finite g e
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfinite.ne)
      (ENNReal.inv_ne_top.mpr hpos.ne')
  have hs : (∫ p, (u p * globalLaplacian g (f : M → ℝ) p) -
      (z p * (f : M → ℝ) p) ∂selectedChartVolume g e) = 0 :=
    (mul_eq_zero.mp hn).resolve_left hc.ne'
  rw [integral_sub hLs hRs] at hs
  exact ⟨hLs, hRs, sub_eq_zero.mp hs⟩

omit [T2Space M] [CompactSpace M] [Nonempty M] [FiniteDimensional ℝ E] in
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

omit [T2Space M] [Nonempty M] in
private theorem supported_chart_transport (a : M) (F : M → ℝ)
    (hF : StronglyMeasurable F) (hI : Integrable F (selectedChartVolume g e))
    (hz : ∀ p, p ∉ (chartAt E a).source → F p = 0) :
    Integrable (fun q => F (basisInverseChart e a q))
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) ∧
      (∫ p, F p ∂selectedChartVolume g e) =
        ∫ q, F (basisInverseChart e a q)
          ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  have hlocal : Integrable F (localChartMeasure g e a) := by
    rw [localChartMeasure_eq_restrict]
    exact hI.mono_measure Measure.restrict_le_self
  rw [localChartMeasure_eq_basisMap] at hlocal
  refine ⟨hlocal.comp_aemeasurable (inverseChart_measurable g e a), ?_⟩
  calc
    _ = ∫ p in (chartAt E a).source, F p ∂selectedChartVolume g e :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p, F p ∂localChartMeasure g e a := by rw [← localChartMeasure_eq_restrict]
    _ = _ := by
      rw [localChartMeasure_eq_basisMap]
      exact integral_map (inverseChart_measurable g e a) hF.aestronglyMeasurable

omit [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem globalGradient_zero_off_support (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) (hp : p ∉ tsupport f) :
    globalGradient g f p = 0 := by
  have hz : f =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hd : (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) = 0 := by
    rw [hz.mfderiv_eq]
    exact mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (M := M) (c := (0 : ℝ)) (x := p)
  have he := globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp))
    (globalGradient g f p)
  rw [hd] at he
  change g.inner p (globalGradient g f p) (globalGradient g f p) = 0 at he
  by_contra hn
  exact (ne_of_gt (g.pos p (globalGradient g f p) hn)) he

omit [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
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
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ χ : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) (he : ψ =ᶠ[𝓝 q] χ) :
    metricLaplacian G ψ q = metricLaplacian G χ q := by
  have hgrad : metricGradient G ψ =ᶠ[𝓝 q] metricGradient G χ := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr he] with y hy
    have hdiff : differentialCoordinates ψ y = differentialCoordinates χ y := by
      funext i
      change fderiv ℝ ψ y (Pi.single i 1) = fderiv ℝ χ y (Pi.single i 1)
      rw [hy.fderiv_eq]
    exact congrArg (fun v => (G y)⁻¹ *ᵥ v) hdiff
  change covariantDivergence G (metricGradient G ψ) q =
    covariantDivergence G (metricGradient G χ) q
  unfold covariantDivergence covariantEndomorphism
  rw [hgrad.fderiv_eq, hgrad.self_of_nhds]

omit [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
private theorem globalized_laplacian_coordinate (a : M) (ψ : (Fin n → ℝ) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ basisChartTarget e a) (q : Fin n → ℝ)
    (hq : q ∈ basisChartTarget e a) :
    globalLaplacian g (globalChartTest e a ψ) (basisInverseChart e a q) =
      metricLaplacian (basisCoordinateMetric g e a) ψ q := by
  have hf := (globalChartTest_contMDiff_compact e a ψ hψ hcψ hsψ).1
  have he := globalLaplacian_eq_basisChart g e a (basisInverseChart e a q)
    ((chartAt E a).map_target hq) (globalChartTest e a ψ) hf
  have hchart : e.equivFunL ((chartAt E a) (basisInverseChart e a q)) = q := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm q))) = q
    rw [(chartAt E a).right_inv hq, e.equivFunL.apply_symm_apply]
  rw [hchart] at he
  refine he.trans (metricLaplacian_congr_germ _ _ _ q ?_)
  filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hq] with y hy
  exact basisCoordinateFunction_globalChartTest e a ψ y hy

/-- Actual source transport for EVERY pair in the closed smooth-Laplacian
graph, not merely a shifted annihilator. The coefficient is literally
rho*inverse Gram, via metricFlux_apply, and both Haar integrabilities follow
from the actual global L2 tests. No chart weak-PDE premise is supplied. -/
theorem graph_chart_test_equation (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ basisChartTarget e a) :
    IntegrableOn (fun q => u (basisInverseChart e a q) *
      divergence (metricFlux (basisCoordinateMetric g e a) ψ) q)
      (basisChartTarget e a) (Pi.basisFun ℝ (Fin n)).addHaar ∧
    IntegrableOn (fun q => z (basisInverseChart e a q) *
      (metricDensity (basisCoordinateMetric g e a) q * ψ q))
      (basisChartTarget e a) (Pi.basisFun ℝ (Fin n)).addHaar ∧
    (∫ q in basisChartTarget e a, u (basisInverseChart e a q) *
      divergence (metricFlux (basisCoordinateMetric g e a) ψ) q
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
    ∫ q in basisChartTarget e a, z (basisInverseChart e a q) *
      (metricDensity (basisCoordinateMetric g e a) q * ψ q)
      ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
  let S := basisChartTarget e a
  let G := basisCoordinateMetric g e a
  let ν := metricCoordinateMeasure G S
  have hS : IsOpen S := basisChartTarget_isOpen e a
  have hG : ContDiffOn ℝ ∞ G S := basisCoordinateMetric_contDiffOn g e a
  have hpos : ∀ q ∈ S, (G q).PosDef := basisCoordinateMetric_posDef g e a
  have hρ : ContinuousOn (metricDensity G) S := (sqrt_det_contDiffOn G S hG hpos).continuousOn
  have hρpos : ∀ q ∈ S, 0 < metricDensity G q :=
    fun q hq => Real.sqrt_pos.mpr (hpos q hq).det_pos
  obtain ⟨hf, _⟩ := globalChartTest_contMDiff_compact e a ψ hψ hcψ hsψ
  let f : scalarAlgebra (E := E) (M := M) := ⟨⟨globalChartTest e a ψ, hf.continuous⟩, hf⟩
  let FL : M → ℝ := fun p => u p * globalLaplacian g (f : M → ℝ) p
  let FR : M → ℝ := fun p => z p * (f : M → ℝ) p
  obtain ⟨hLI, hRI, hpair⟩ := selected_graph_test_pair g e u z hgraph f
  have hLs : StronglyMeasurable FL := (Lp.stronglyMeasurable u).mul
    (globalLaplacian_contMDiff g (f : M → ℝ) f.property).continuous.stronglyMeasurable
  have hRs : StronglyMeasurable FR := (Lp.stronglyMeasurable z).mul hf.continuous.stronglyMeasurable
  have hsupp := globalChartTest_tsupport_subset e a ψ hcψ hsψ
  have hLsupp : tsupport (globalLaplacian g (f : M → ℝ)) ⊆ tsupport (f : M → ℝ) :=
    globalLaplacian_support_subset g (f : M → ℝ) f.property
  have hfzero : ∀ p, p ∉ (chartAt E a).source → (f : M → ℝ) p = 0 := by
    intro p hp
    by_contra hn
    exact hp (hsupp (subset_tsupport _ hn))
  have hLzero : ∀ p, p ∉ (chartAt E a).source → globalLaplacian g (f : M → ℝ) p = 0 := by
    intro p hp
    by_contra hn
    exact hp (hsupp (hLsupp (subset_tsupport _ hn)))
  obtain ⟨hLcI, hLcEq⟩ := supported_chart_transport g e a FL hLs hLI
    (fun p hp => by dsimp only [FL]; rw [hLzero p hp, mul_zero])
  obtain ⟨hRcI, hRcEq⟩ := supported_chart_transport g e a FR hRs hRI
    (fun p hp => by dsimp only [FR]; rw [hfzero p hp, mul_zero])
  have hνS : ∀ᵐ q ∂ν, q ∈ S :=
    (withDensity_absolutelyContinuous ((Pi.basisFun ℝ (Fin n)).addHaar.restrict S)
      (fun q => ENNReal.ofReal (metricDensity G q))).ae_le (ae_restrict_mem hS.measurableSet)
  have heL : (fun q => FL (basisInverseChart e a q)) =ᵐ[ν]
      fun q => u (basisInverseChart e a q) * metricLaplacian G ψ q := by
    filter_upwards [hνS] with q hq
    exact congrArg (fun t : ℝ => u (basisInverseChart e a q) * t)
      (globalized_laplacian_coordinate g e a ψ hψ hcψ hsψ q hq)
  have heR : (fun q => FR (basisInverseChart e a q)) =ᵐ[ν]
      fun q => z (basisInverseChart e a q) * ψ q := by
    filter_upwards [hνS] with q hq
    exact congrArg (fun t : ℝ => z (basisInverseChart e a q) * t)
      (basisCoordinateFunction_globalChartTest e a ψ q hq)
  have hLn : Integrable (fun q => u (basisInverseChart e a q) * metricLaplacian G ψ q) ν :=
    hLcI.congr heL
  have hRn : Integrable (fun q => z (basisInverseChart e a q) * ψ q) ν := hRcI.congr heR
  have hνeq : (∫ q, u (basisInverseChart e a q) * metricLaplacian G ψ q ∂ν) =
      ∫ q, z (basisInverseChart e a q) * ψ q ∂ν := by
    calc
      _ = ∫ q, FL (basisInverseChart e a q) ∂ν := (integral_congr_ae heL).symm
      _ = ∫ p, FL p ∂selectedChartVolume g e := hLcEq.symm
      _ = ∫ p, FR p ∂selectedChartVolume g e := hpair
      _ = ∫ q, FR (basisInverseChart e a q) ∂ν := hRcEq
      _ = _ := integral_congr_ae heR
  have hLW : IntegrableOn (fun q => metricDensity G q *
      (u (basisInverseChart e a q) * metricLaplacian G ψ q)) S
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ (Fin n)) S hS (metricDensity G) _
      hρ (fun q hq => (hρpos q hq).le)).mp hLn
  have hRW : IntegrableOn (fun q => metricDensity G q *
      (z (basisInverseChart e a q) * ψ q)) S (Pi.basisFun ℝ (Fin n)).addHaar :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ (Fin n)) S hS (metricDensity G) _
      hρ (fun q hq => (hρpos q hq).le)).mp hRn
  have hWeq : (∫ q in S, metricDensity G q *
      (u (basisInverseChart e a q) * metricLaplacian G ψ q)
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
      ∫ q in S, metricDensity G q * (z (basisInverseChart e a q) * ψ q)
        ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
    rw [← integral_localCoordinateMeasure (Pi.basisFun ℝ (Fin n)) S hS (metricDensity G) _
      hρ (fun q hq => (hρpos q hq).le),
      ← integral_localCoordinateMeasure (Pi.basisFun ℝ (Fin n)) S hS (metricDensity G) _
        hρ (fun q hq => (hρpos q hq).le)]
    exact hνeq
  have heLW : (fun q => metricDensity G q *
      (u (basisInverseChart e a q) * metricLaplacian G ψ q)) =ᵐ[
        (Pi.basisFun ℝ (Fin n)).addHaar.restrict S]
      fun q => u (basisInverseChart e a q) * divergence (metricFlux G ψ) q := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
    rw [← density_mul_metricLaplacian G S hS hG hpos ψ hψ.contDiffOn q hq]
    ring
  have heRW : (fun q => metricDensity G q * (z (basisInverseChart e a q) * ψ q)) =ᵐ[
      (Pi.basisFun ℝ (Fin n)).addHaar.restrict S]
      fun q => z (basisInverseChart e a q) * (metricDensity G q * ψ q) :=
    Eventually.of_forall (fun q => by ring)
  exact ⟨hLW.congr heLW, hRW.congr heRW,
    (integral_congr_ae heLW).symm.trans (hWeq.trans (integral_congr_ae heRW))⟩

/-- Actual readouts above the SAME graph input. The weak coordinate derivative
is supplied by the proved completion construction, not by a caller H1/PDE
premise; the energy lift is fixed to I*(u-z), not an existential replacement. -/
theorem graph_coordinate_readouts (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a) :
    let U := graphEnergyLift g e u z
    let W := readout g e a χ hχ hcχ hsχ none U
    let V := fun j => readout g e a χ hχ hcχ hsχ (some j) U
    ((W : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      fun q => χ q * u (basisInverseChart e a q)) ∧
    ∀ (j : Fin n) (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ q, W q * fderiv ℝ ψ q (Pi.single j 1) ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
        -(∫ q, V j q * ψ q ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
  have hi := (graphEnergyLift_data g e u z hgraph).1
  have hv := value_readout_ae g e a χ hχ hcχ hsχ (graphEnergyLift g e u z)
  rw [hi] at hv
  refine ⟨hv, ?_⟩
  intro j ψ hψ hcψ
  exact readout_weak_derivative g e a χ hχ hcχ hsχ j (graphEnergyLift g e u z) ψ hψ hcψ

end NumStability.Geometry.Manifold.RiemannianGraphChartTestEquation

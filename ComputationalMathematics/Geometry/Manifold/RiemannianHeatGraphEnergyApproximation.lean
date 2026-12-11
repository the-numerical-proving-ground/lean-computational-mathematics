import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianGraphIdentification
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEnergyRange
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient
import Mathlib.Topology.Sequences

/-!
# Positive-time heat graph and energy approximation

For a positive time, the real heat value and its weak Laplacian lie in the closed graph
of the smooth Laplacian. Density of the range of the shifted smooth operator gives a
smooth sequence approximating the heat preimage, and the resolvent and adjoint
identities transport this one sequence to simultaneous limits in L2, for the Laplacian,
in the completed energy space and for the completed gradient. No smooth heat
representative, bounded graph approximation, nonlinear Gamma2 convergence, Fisher
information decay or logarithmic Sobolev inequality is asserted.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatGraphEnergyApproximation
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianLaplacianSmoothLinear RiemannianEnergyHilbert
open RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianRealHeat RiemannianResolvent RiemannianHeatEnergyRange
open RiemannianCompletedGradient RiemannianLaplacianGraphClosure
open RiemannianLaplacianGraphIdentification
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev smoothVector (f : scalarAlgebra (E := E) (M := M)) : energyHilbert g e :=
  ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) : energyHilbert g e)

set_option backward.isDefEq.respectTransparency false in
private theorem smoothVector_eq_adjoint_shift
    (f : scalarAlgebra (E := E) (M := M)) :
    smoothVector g e f = (energyInclusion g e).adjoint (shiftedSmooth g e f) := by
  apply energyInclusion_injective g e
  change energyInclusion g e
    ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) : energyHilbert g e) =
      energyInclusion g e ((energyInclusion g e).adjoint (shiftedSmooth g e f))
  rw [energyInclusion_on_smooth]
  change smoothInclusion g e f = metricResolvent g e (shiftedSmooth g e f)
  exact (metricResolvent_on_smooth g e f).symm

/-- For a positive time, the heat value and its weak Laplacian form a pair in the
closed graph of the smooth Laplacian. -/
theorem heat_pair_mem_closedGraph
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {t : ℝ} (ht : 0 < t) :
    (realMetricHeat g e t u, metricHeatWeakLaplacian g e t u) ∈
      closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) := by
  apply (RiemannianLaplacianGraphIdentification.closedGraph_mem_iff_resolvent_identity
    g e (realMetricHeat g e t u, metricHeatWeakLaplacian g e t u)).2
  change metricResolvent g e
    (realMetricHeat g e t u -
      (realMetricHeat g e t u - metricHeatPreimage g e t u)) = realMetricHeat g e t u
  have he : realMetricHeat g e t u -
      (realMetricHeat g e t u - metricHeatPreimage g e t u) = metricHeatPreimage g e t u := by
    abel
  rw [he]
  exact metricResolvent_metricHeatPreimage g e ht u

set_option backward.isDefEq.respectTransparency false in
/-- A single smooth sequence approximates a positive-time heat value simultaneously
in L2, in the Laplacian graph, in the completed energy space and in the completed
gradient. No bound on its pointwise range or on nonlinear second-order expressions is
claimed. -/
theorem exists_heat_smooth_graph_energy_approximation
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {t : ℝ} (ht : 0 < t) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 (realMetricHeat g e t u)) ∧
      Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop
        (𝓝 (metricHeatWeakLaplacian g e t u)) ∧
      Tendsto (fun k => smoothVector g e (f k)) atTop
        (𝓝 (metricHeatEnergyLift g e t u)) ∧
      Tendsto (fun k => completedGradient g e (smoothVector g e (f k))) atTop
        (𝓝 (completedGradient g e (metricHeatEnergyLift g e t u))) := by
  let p := metricHeatPreimage g e t u
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((RiemannianLaplacianGraphIdentification.shiftedSmooth_denseRange g e) p)
  choose f hf using hs
  have hshift : Tendsto (fun k => shiftedSmooth g e (f k)) atTop (𝓝 p) :=
    hlim.congr' (Eventually.of_forall fun k => (hf k).symm)
  have hR := ((metricResolvent g e).continuous.tendsto p).comp hshift
  have hRpoint (k : ℕ) : metricResolvent g e (shiftedSmooth g e (f k)) =
      smoothInclusion g e (f k) := metricResolvent_on_smooth g e (f k)
  have hRp : metricResolvent g e p = realMetricHeat g e t u :=
    metricResolvent_metricHeatPreimage g e ht u
  rw [hRp] at hR
  have hI : Tendsto (fun k => smoothInclusion g e (f k)) atTop
      (𝓝 (realMetricHeat g e t u)) :=
    hR.congr' (Eventually.of_forall hRpoint)
  have hA := (((energyInclusion g e).adjoint).continuous.tendsto p).comp hshift
  change Tendsto (fun k => (energyInclusion g e).adjoint (shiftedSmooth g e (f k)))
    atTop (𝓝 (metricHeatEnergyLift g e t u)) at hA
  have hE : Tendsto (fun k => smoothVector g e (f k)) atTop
      (𝓝 (metricHeatEnergyLift g e t u)) :=
    hA.congr' (Eventually.of_forall fun k => (smoothVector_eq_adjoint_shift g e (f k)).symm)
  have hL := hI.sub hshift
  change Tendsto (fun k => smoothInclusion g e (f k) - shiftedSmooth g e (f k)) atTop
    (𝓝 (metricHeatWeakLaplacian g e t u)) at hL
  have hLpoint (k : ℕ) : smoothInclusion g e (f k) - shiftedSmooth g e (f k) =
      smoothInclusion g e (smoothLaplacian g (f k)) := by
    dsimp only [shiftedSmooth]
    abel
  refine ⟨f, hI, hL.congr' (Eventually.of_forall hLpoint), hE, ?_⟩
  exact ((completedGradient g e).continuous.tendsto _).comp hE

end NumStability.Geometry.Manifold.RiemannianHeatGraphEnergyApproximation

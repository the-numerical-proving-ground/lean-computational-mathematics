import ComputationalMathematics.Geometry.Manifold.RiemannianAnnihilatorEnergyLift
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Shifted-range density and actual Laplacian graph identification

A genuine smooth bump centered at zero with inner radius one and outer radius
two is normalized against the original finite-Pi basis Haar measure. Its
smoothness, compact support, nonnegativity and actual integral one follow from
the pinned bump API, including dimension zero. The compact-chart construction
provides a finite elliptic chart cover. These choices
instantiate the previously proved actual annihilator energy lift, shifted
smooth range density and exact graph-closure/resolvent relation. No auxiliary
cover, kernel, PDE, H1, coercivity, smoothing or density profile is a caller input.

Original model, Pi, tangent, normalized-L2 and completed energy norms are
unchanged. All finite dimensions including zero, disconnected and nonorientable
manifolds are retained. Nonemptiness serves actual normalized probability
volume. Spatial heat regularity, Fisher identification, logarithmic Sobolev
and concentration are treated separately.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianLaplacianGraphIdentification

open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianEnergyHilbert RiemannianVolumeGluing RiemannianVolumeMass
open FiniteEllipticChartPartition
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

/-- Ordinary actual finite-Pi bump data, constructed with the original Pi norm
and basis Haar measure, including the singleton zero-dimensional Pi space. -/
theorem exists_normalizedCoordinateKernel (n : ℕ) :
    ∃ κ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      (∀ z, 0 ≤ κ z) ∧ (∫ z, κ z ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1 := by
  let χ : ContDiffBump (0 : Fin n → ℝ) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  let μ : Measure (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).addHaar
  refine ⟨χ.normed μ, χ.contDiff_normed, χ.hasCompactSupport_normed (μ := μ), ?_, ?_⟩
  · intro z
    exact χ.nonneg_normed z
  · exact χ.integral_normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- The genuine annihilation equation alone gives a lift into the SAME actual
energy completion above the SAME normalized-L2 vector, with an actual bound. -/
theorem exists_energyLift_of_shifted_annihilator
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) :
    ∃ R ≥ (0 : ℝ), ∃ v : energyHilbert g e,
      ‖v‖ ≤ R ∧ energyInclusion g e v = w ∧
        ‖v‖ ^ 2 - ‖energyInclusion g e v‖ ^ 2 ≤ R ^ 2 := by
  obtain ⟨κ, hκ, hc, hκ0, hκ1⟩ := exists_normalizedCoordinateKernel n
  exact RiemannianAnnihilatorEnergyLift.exists_energyLift_of_shifted_annihilator
    g e (selectedEllipticChartCover e) κ hκ hc hκ0 hκ1 w hw

/-- The actual shifted smooth Laplacian range is dense, with no caller cover,
kernel, graph density or coercivity assumption. -/
theorem shiftedSmooth_denseRange :
    DenseRange (RiemannianLaplacianGraphClosure.shiftedSmooth g e) := by
  obtain ⟨κ, hκ, hc, hκ0, hκ1⟩ := exists_normalizedCoordinateKernel n
  exact RiemannianAnnihilatorEnergyLift.shiftedSmooth_denseRange
    g e (selectedEllipticChartCover e) κ hκ hc hκ0 hκ1

/-- The actual smooth Laplacian graph closure is exactly the actual resolvent
relation; its former shifted-range condition has now been derived. -/
theorem closedGraph_mem_iff_resolvent_identity
    (z : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e)) :
    z ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ↔
      RiemannianResolvent.metricResolvent g e (z.1 - z.2) = z.1 := by
  obtain ⟨κ, hκ, hc, hκ0, hκ1⟩ := exists_normalizedCoordinateKernel n
  exact RiemannianAnnihilatorEnergyLift.closedGraph_mem_iff_resolvent_identity
    g e (selectedEllipticChartCover e) κ hκ hc hκ0 hκ1 z

end NumStability.Geometry.Manifold.RiemannianLaplacianGraphIdentification

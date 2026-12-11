import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance
import ComputationalMathematics.Geometry.Manifold.SmoothScalarDensity
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.NormNum

/-!
# A genuine dense smooth L2 core for actual Riemannian volume

Actual canonical metric topology and proved finite volume imply weak regularity.
Actual finite and probability witnesses construct the continuous L2 inclusion
maps; no finiteness or regularity assumption is supplied. Actual smooth density
then proves a genuine dense linear domain in L2 of normalized metric volume.
The original model and tangent norms, and finite dimension zero, are retained.
Nonemptiness is used only for normalization to a probability. Closed realization
of the Laplacian and heat flow remain separate.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianSmoothL2Core
open RiemannianVolumeGluing RiemannianVolumeMass CanonicalRiemannianDistance
open SmoothScalarDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T3Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
/-- Weak regularity follows from the actual finite chart volume and canonical
metric topology, rather than an input measure profile. -/
theorem chartVolume_weaklyRegular (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) : (chartVolume g e C).WeaklyRegular := by
  let : EMetricSpace M := canonicalEMetricSpace g
  let : IsFiniteMeasure (chartVolume g e C) := ⟨chartVolume_finite g e C⟩
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite mass constructs the actual continuous L2 inclusion. -/
def chartContinuousToL2 (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) :
    C(M, ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) (chartVolume g e C) := by
  letI : IsFiniteMeasure (chartVolume g e C) := ⟨chartVolume_finite g e C⟩
  exact ContinuousMap.toLp (2 : ℝ≥0∞) (chartVolume g e C) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Smooth functions are genuinely dense for the actual volume, after deriving
both measure hypotheses used by the proved scalar density theorem. -/
theorem chartVolume_smooth_toLp_denseRange (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) :
    DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
      chartContinuousToL2 g e C (f : C(M, ℝ))) := by
  let : IsFiniteMeasure (chartVolume g e C) := ⟨chartVolume_finite g e C⟩
  let : (chartVolume g e C).WeaklyRegular := chartVolume_weaklyRegular g e C
  change DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
    ContinuousMap.toLp (2 : ℝ≥0∞) (chartVolume g e C) ℝ (f : C(M, ℝ)))
  exact smooth_toLp_denseRange (E := E) (M := M) (chartVolume g e C)

section Normalized
variable [Nonempty M]

set_option backward.isDefEq.respectTransparency false in
/-- Actual probability normalization is weakly regular. -/
theorem normalizedChartVolume_weaklyRegular (e : Module.Basis ι ℝ E) :
    (normalizedChartVolume g e).WeaklyRegular := by
  let : EMetricSpace M := canonicalEMetricSpace g
  let : IsProbabilityMeasure (normalizedChartVolume g e) :=
    normalizedChartVolume_probability g e
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The proved actual probability constructs its continuous L2 inclusion. -/
def normalizedContinuousToL2 (e : Module.Basis ι ℝ E) :
    C(M, ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) (normalizedChartVolume g e) := by
  letI : IsProbabilityMeasure (normalizedChartVolume g e) :=
    normalizedChartVolume_probability g e
  exact ContinuousMap.toLp (2 : ℝ≥0∞) (normalizedChartVolume g e) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Normalized actual volume retains genuine smooth L2 density. -/
theorem normalizedChartVolume_smooth_toLp_denseRange (e : Module.Basis ι ℝ E) :
    DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
      normalizedContinuousToL2 g e (f : C(M, ℝ))) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) :=
    normalizedChartVolume_probability g e
  let : (normalizedChartVolume g e).WeaklyRegular := normalizedChartVolume_weaklyRegular g e
  change DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
    ContinuousMap.toLp (2 : ℝ≥0∞) (normalizedChartVolume g e) ℝ (f : C(M, ℝ)))
  exact smooth_toLp_denseRange (E := E) (M := M) (normalizedChartVolume g e)

set_option backward.isDefEq.respectTransparency false in
/-- The actual linear smooth domain is the literal range of the actual L2
inclusion restricted to genuine smooth scalar functions. -/
def normalizedSmoothDomain (e : Module.Basis ι ℝ E) :
    Submodule ℝ (Lp ℝ (2 : ℝ≥0∞) (normalizedChartVolume g e)) :=
  LinearMap.range ((normalizedContinuousToL2 g e).toLinearMap.domRestrict
    (scalarAlgebra (E := E) (M := M)).toSubmodule)

set_option backward.isDefEq.respectTransparency false in
/-- The actual constructed smooth linear domain is dense. -/
theorem normalizedSmoothDomain_dense (e : Module.Basis ι ℝ E) :
    Dense (normalizedSmoothDomain g e : Set (Lp ℝ (2 : ℝ≥0∞) (normalizedChartVolume g e))) := by
  change DenseRange (fun f : scalarAlgebra (E := E) (M := M) =>
    normalizedContinuousToL2 g e (f : C(M, ℝ)))
  exact normalizedChartVolume_smooth_toLp_denseRange g e

end Normalized
end NumStability.Geometry.Manifold.RiemannianSmoothL2Core

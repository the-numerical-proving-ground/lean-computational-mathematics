import ComputationalMathematics.Analysis.InnerProductSpace.DirichletResolvent
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyHilbert

/-!
# The actual Riemannian energy resolvent

The actual metric, actual normalized volume and actual smooth Laplacian build
the bounded energy resolvent. All hypotheses of the generic construction are
discharged by the preceding geometric theorems. It is symmetric, nonnegative,
contractive and injective with dense image, and satisfies the genuine inverse
identity on every smooth representative. Heat flow remains separate work.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianResolvent
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianLaplacianSmoothLinear
open NumStability.Analysis.InnerProductSpace.DirichletResolvent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩


set_option backward.isDefEq.respectTransparency false in
/-- The resolvent is actually constructed from the actual metric Laplacian. -/
def metricResolvent : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) := resolvent (actualOperator g e)

/-- Genuine Green symmetry yields symmetry of the actual resolvent. -/
theorem metricResolvent_symmetric (u v : Lp ℝ 2 (normalizedChartVolume g e)) :
    inner ℝ (metricResolvent g e u) v = inner ℝ u (metricResolvent g e v) :=
  resolvent_symmetric (actualOperator g e) u v

/-- The actual constructed resolvent is nonnegative. -/
theorem metricResolvent_nonneg (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    0 ≤ inner ℝ (metricResolvent g e u) u :=
  resolvent_nonneg (actualOperator g e) u

/-- Actual metric energy coercivity gives a contraction in the original L2 norm. -/
theorem metricResolvent_norm_le (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    ‖metricResolvent g e u‖ ≤ ‖u‖ := resolvent_norm_le (actualOperator g e) u

/-- The actual operator equals its genuine Hilbert adjoint. -/
theorem metricResolvent_adjoint :
    ContinuousLinearMap.adjoint (metricResolvent g e) = metricResolvent g e :=
  resolvent_adjoint (actualOperator g e)

/-- Actual smooth density gives zero kernel of the actual resolvent. -/
theorem metricResolvent_injective : Function.Injective (metricResolvent g e) :=
  resolvent_injective (actualOperator g e) (normalizedSmoothDomain_dense g e)

/-- The genuine constructed resolvent has dense image. -/
theorem metricResolvent_denseRange : DenseRange (metricResolvent g e) :=
  resolvent_denseRange (actualOperator g e) (normalizedSmoothDomain_dense g e)

set_option backward.isDefEq.respectTransparency false in
/-- On every actual smooth function R(f-Lf)=f in the same normalized L2 space. -/
theorem metricResolvent_on_smooth (f : scalarAlgebra (E := E) (M := M)) :
    metricResolvent g e (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) =
      smoothInclusion g e f := by
  have h := resolvent_value_minus_operator (actualOperator g e) (smoothEnergyVector g e f)
  change metricResolvent g e
    (smoothInclusion g e f - laplacianOnL2Domain g e ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩) =
      smoothInclusion g e f at h
  rwa [laplacianOnL2Domain_apply] at h

end NumStability.Geometry.Manifold.RiemannianResolvent

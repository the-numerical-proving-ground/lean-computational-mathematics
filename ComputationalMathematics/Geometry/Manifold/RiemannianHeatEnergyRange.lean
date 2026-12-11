import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeatPreimage
import ComputationalMathematics.Geometry.Manifold.RiemannianRealHeat
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyHilbert

/-!
# Actual positive-time heat values in the completed Riemannian energy space

The actual inverse-power CFC preimage
preserves included real L2. Its actual resolvent factorization and R=I I*
construct an energy-space lift of every positive-time heat value. Genuine
adjoint duality proves the completed-energy weak Laplacian pairing. The actual
energy/core duality identifies this weak Laplacian against EVERY genuine smooth
test with the already constructed smooth metric Laplacian.

All operators, norms, normalized volume and original finite model are the
existing ones. No energy-range, weak PDE, regularity or smoothing profile is
assumed. No pointwise spatial regularity or elliptic/entropy/LSI conclusion
is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatEnergyRange

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianResolvent
open RiemannianComplexResolvent RiemannianL2Heat RiemannianRealHeat
open NumStability.MeasureTheory.Function
open NumStability.Analysis.InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual real restriction of the genuine divided-heat CFC operator. -/
def metricHeatPreimage (t : ℝ) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) :=
  L2CFCRealInvariance.realRestriction (normalizedChartVolume g e)
    (DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t)

/-- The literal adjoint lift into the SAME actual completed energy Hilbert space. -/
def metricHeatEnergyLift (t : ℝ) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ] energyHilbert g e :=
  (energyInclusion g e).adjoint.comp (metricHeatPreimage g e t)

/-- The actual L2 candidate for the weak metric Laplacian of the heat value. -/
def metricHeatWeakLaplacian (t : ℝ) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) := realMetricHeat g e t - metricHeatPreimage g e t

private theorem preimage_preservesReal (t : ℝ) :
    L2CFCRealInvariance.PreservesReal (normalizedChartVolume g e)
      (DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t) := by
  apply L2CFCRealInvariance.cfc_preservesReal (normalizedChartVolume g e)
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e).isSelfAdjoint
  exact L2CFCRealInvariance.complexification_preservesReal (normalizedChartVolume g e)
    (metricResolvent g e)

/-- Actual real CFC invariance gives the exact preimage inclusion identity. -/
theorem ofReal_metricHeatPreimage (t : ℝ) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (metricHeatPreimage g e t u) =
      DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) :=
  L2CFCRealInvariance.ofReal_realRestriction (normalizedChartVolume g e) _
    (preimage_preservesReal g e t) u

/-- The actual scalar cancellation constructs a real resolvent preimage of every heat value. -/
theorem metricResolvent_metricHeatPreimage {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    metricResolvent g e (metricHeatPreimage g e t u) = realMetricHeat g e t u := by
  have hf := DirichletCFCHeatPreimage.heat_eq_resolvent_mul_preimageOperator
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e) ht
  have he := congrArg (fun A : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
      Lp ℂ 2 (normalizedChartVolume g e) =>
      A (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)) hf
  change complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) =
    complexMetricResolvent g e
      (DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)) at he
  rw [← ofReal_realMetricHeat, ← ofReal_metricHeatPreimage, complexMetricResolvent_ofReal] at he
  have hr := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) he
  simpa only [L2ComplexCoordinates.realPart_ofReal] using hr.symm

/-- Every actual positive-time heat value has this constructed energy-space representative. -/
theorem metricHeatEnergyLift_image {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    energyInclusion g e (metricHeatEnergyLift g e t u) = realMetricHeat g e t u := by
  change metricResolvent g e (metricHeatPreimage g e t u) = realMetricHeat g e t u
  exact metricResolvent_metricHeatPreimage g e ht u

private theorem lift_pairing (t : ℝ) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (w : energyHilbert g e) :
    inner ℝ (metricHeatEnergyLift g e t u) w =
      inner ℝ (metricHeatPreimage g e t u) (energyInclusion g e w) := by
  change inner ℝ ((energyInclusion g e).adjoint (metricHeatPreimage g e t u)) w = _
  exact ContinuousLinearMap.adjoint_inner_left (energyInclusion g e) w (metricHeatPreimage g e t u)

/-- The genuine completed Dirichlet pairing equals the actual weak L2 Laplacian pairing. -/
theorem metricHeatEnergyLift_weak_pairing {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (w : energyHilbert g e) :
    inner ℝ (metricHeatEnergyLift g e t u) w -
        inner ℝ (energyInclusion g e (metricHeatEnergyLift g e t u)) (energyInclusion g e w) =
      -inner ℝ (metricHeatWeakLaplacian g e t u) (energyInclusion g e w) := by
  rw [metricHeatEnergyLift_image g e ht u, lift_pairing]
  change inner ℝ (metricHeatPreimage g e t u) (energyInclusion g e w) -
      inner ℝ (realMetricHeat g e t u) (energyInclusion g e w) =
    -inner ℝ (realMetricHeat g e t u - metricHeatPreimage g e t u) (energyInclusion g e w)
  rw [inner_sub_left]
  ring

/-- Against every genuine smooth test this is the SAME actual metric Laplacian, by core duality. -/
theorem metricHeatWeakLaplacian_smooth_test {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (f : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (metricHeatWeakLaplacian g e t u) (smoothInclusion g e f) =
      inner ℝ (realMetricHeat g e t u) (smoothInclusion g e (smoothLaplacian g f)) := by
  have hp := DirichletEnergyEmbedding.completed_inner_on_vector (actualOperator g e)
    (metricHeatEnergyLift g e t u) (smoothEnergyVector g e f)
  change inner ℝ (metricHeatEnergyLift g e t u)
      ((smoothEnergyVector g e f : DirichletEnergyCompletion.EnergyVector (actualOperator g e)) :
        energyHilbert g e) =
    inner ℝ (energyInclusion g e (metricHeatEnergyLift g e t u))
      (smoothInclusion g e f - laplacianOnL2Domain g e
        ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩) at hp
  rw [laplacianOnL2Domain_apply, metricHeatEnergyLift_image g e ht u, inner_sub_right] at hp
  have ha := lift_pairing g e t u
    ((smoothEnergyVector g e f : DirichletEnergyCompletion.EnergyVector (actualOperator g e)) :
      energyHilbert g e)
  rw [energyInclusion_on_smooth] at ha
  change inner ℝ (realMetricHeat g e t u - metricHeatPreimage g e t u) (smoothInclusion g e f) = _
  rw [inner_sub_left]
  linarith [ha, hp]

end NumStability.Geometry.Manifold.RiemannianHeatEnergyRange

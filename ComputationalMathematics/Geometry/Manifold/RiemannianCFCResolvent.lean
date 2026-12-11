import ComputationalMathematics.Analysis.InnerProductSpace.ContractiveResolventAffine
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCResolvent
import ComputationalMathematics.Geometry.Manifold.RiemannianMarkovResolvent
import ComputationalMathematics.Geometry.Manifold.RiemannianComplexResolvent
import ComputationalMathematics.MeasureTheory.Function.L2CFCRealInvariance

/-!
# The actual Riemannian variational resolvent equals rational functional calculus

Actual complexification and real CFC invariance construct a real restriction of
the genuine rational CFC operator on the same normalized volume. Its actual
affine equation and variational uniqueness identify it with the already
constructed all-positive-step Riemannian resolvent. No identification, order,
Euler, heat or PDE profile is a premise. All finite models including zero
and all original Hilbert norms are retained.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianCFCResolvent

open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianResolvent
open RiemannianMarkovResolvent RiemannianComplexResolvent
open NumStability.Analysis.InnerProductSpace
open NumStability.MeasureTheory.Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e

/-- The literal real restriction of the genuine rational CFC value. -/
def metricCFCStep (h : ℝ) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) :=
  L2CFCRealInvariance.realRestriction (normalizedChartVolume g e)
    (DirichletCFCResolvent.step (complexMetricResolvent g e) h)

/-- Actual real CFC invariance applies to the actual complexified geometric resolvent. -/
theorem metricCFCStep_preservesReal (h : ℝ) :
    L2CFCRealInvariance.PreservesReal (normalizedChartVolume g e)
      (DirichletCFCResolvent.step (complexMetricResolvent g e) h) := by
  apply L2CFCRealInvariance.cfc_preservesReal (normalizedChartVolume g e)
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e).isSelfAdjoint
  exact L2CFCRealInvariance.complexification_preservesReal (normalizedChartVolume g e)
    (metricResolvent g e)

/-- The actual real restriction intertwines with its complex value on included data. -/
theorem ofReal_metricCFCStep (h : ℝ) (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (metricCFCStep g e h f) =
      DirichletCFCResolvent.step (complexMetricResolvent g e) h
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f) :=
  L2CFCRealInvariance.ofReal_realRestriction (normalizedChartVolume g e) _
    (metricCFCStep_preservesReal g e h) f

/-- Genuine CFC scalar cancellation and actual variational uniqueness establish equality. -/
theorem metricCFCStep_eq_metricStepResolvent (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    metricCFCStep g e h f = metricStepResolvent g e h hh f := by
  apply ContractiveResolventAffine.eq_stepResolvent_of_affine (energyInclusion g e)
    (energyInclusion_norm_le g e) h hh f
  have he := DirichletCFCResolvent.step_affine_identity (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) hh
  have hx := congrArg (fun T : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
      Lp ℂ 2 (normalizedChartVolume g e) => L2ComplexCoordinates.realPart
      (normalizedChartVolume g e) (T (L2ComplexCoordinates.ofReal
        (normalizedChartVolume g e) f))) he
  change L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (h • DirichletCFCResolvent.step (complexMetricResolvent g e) h
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f) +
        (1 - h) • complexMetricResolvent g e
          (DirichletCFCResolvent.step (complexMetricResolvent g e) h
            (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f))) =
    L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricResolvent g e (L2ComplexCoordinates.ofReal
        (normalizedChartVolume g e) f)) at hx
  rw [← ofReal_metricCFCStep g e h f, complexMetricResolvent_ofReal,
    complexMetricResolvent_ofReal] at hx
  simp only [map_add, map_smul, L2ComplexCoordinates.realPart_ofReal] at hx
  exact hx

end NumStability.Geometry.Manifold.RiemannianCFCResolvent

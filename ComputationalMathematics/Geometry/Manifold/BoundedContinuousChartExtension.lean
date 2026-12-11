import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Actual bounded measurable zero extensions of chart observables

The original compact continuous observable is pulled
back by the actual basis chart inverse and extended by zero outside the actual
chart target. The result is measurable and uniformly bounded, hence locally
integrable for any genuine Haar measure. No chart-boundary continuity is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.BoundedContinuousChartExtension

open BasisChartCoordinates BasisChartDifferentialTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  {ι : Type*} [Fintype ι]

/-- The actual chart pullback, extended by zero on its actual target complement. -/
def zeroExtendedCoordinates (e : Module.Basis ι ℝ E) (a : M) (f : C(M,ℝ)) : (ι → ℝ) → ℝ := by
  classical
  exact (basisChartTarget e a).piecewise (fun x => f (basisInverseChart e a x)) (fun _ => 0)

omit [CompactSpace M] in
/-- Exact original coordinate values are retained everywhere in the genuine target. -/
theorem zeroExtendedCoordinates_eq (e : Module.Basis ι ℝ E) (a : M) (f : C(M,ℝ))
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) :
    zeroExtendedCoordinates e a f x = f (basisInverseChart e a x) := by
  classical
  exact Set.piecewise_eq_of_mem (basisChartTarget e a) _ _ hx

omit [CompactSpace M] in
/-- Openness and true inverse-chart continuity give measurable zero extension. -/
theorem zeroExtendedCoordinates_measurable (e : Module.Basis ι ℝ E) (a : M) (f : C(M,ℝ)) :
    Measurable (zeroExtendedCoordinates e a f) := by
  classical
  have hi : ContinuousOn (basisInverseChart e a) (basisChartTarget e a) :=
    (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn (fun _ h => h)
  exact (f.continuous.comp_continuousOn hi).measurable_piecewise continuousOn_const
    (basisChartTarget_isOpen e a).measurableSet

/-- The true compact uniform bound of the original observable bounds its extension. -/
theorem zeroExtendedCoordinates_norm_le (e : Module.Basis ι ℝ E) (a : M) (f : C(M,ℝ))
    (x : ι → ℝ) : ‖zeroExtendedCoordinates e a f x‖ ≤ ‖f‖ := by
  classical
  by_cases hx : x ∈ basisChartTarget e a
  · rw [zeroExtendedCoordinates_eq e a f x hx]
    exact f.norm_coe_le_norm _
  · simp only [zeroExtendedCoordinates, Set.piecewise_eq_of_notMem _ _ _ hx, norm_zero]
    exact norm_nonneg f

/-- The actual bounded measurable extension is locally integrable; no
continuity across the chart boundary or extra extension hypothesis is used. -/
theorem zeroExtendedCoordinates_locallyIntegrable (e : Module.Basis ι ℝ E) (a : M) (f : C(M,ℝ))
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ] :
    LocallyIntegrable (zeroExtendedCoordinates e a f) μ := by
  apply (locallyIntegrable_const (μ := μ) ‖f‖).mono
    (zeroExtendedCoordinates_measurable e a f).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using
      zeroExtendedCoordinates_norm_le e a f x

end NumStability.Geometry.Manifold.BoundedContinuousChartExtension

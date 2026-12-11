import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeatDerivative
import ComputationalMathematics.Geometry.Manifold.RiemannianRealHeat
import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianL2

/-!
# Actual heat-time differentiation on the genuine smooth Laplacian core

The actual identity R(f-Lf)=f puts every
genuine smooth input in the range of the SAME constructed energy resolvent.
Actual complexification transports this identity. True CFC commutation and
the genuine resolvent-range time derivative then identify the Hilbert-time
derivative with heat(t) applied to the actual smooth Laplacian. Actual real
inclusion/extraction gives the SAME statement for the constructed real heat.
There is no derivative, generator or PDE premise. No spatial smoothness of
the evolved input, elliptic regularity, entropy or LSI conclusion is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatCoreDerivative

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianVolumeGluing RiemannianResolvent RiemannianComplexResolvent
open RiemannianL2Heat RiemannianRealHeat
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
local instance : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e

/-- The genuine smooth-core inverse identity transports through actual complexification. -/
theorem complexMetricResolvent_on_smooth (f : scalarAlgebra (E := E) (M := M)) :
    complexMetricResolvent g e
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f))) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f) := by
  rw [complexMetricResolvent_ofReal, metricResolvent_on_smooth]

set_option backward.isDefEq.respectTransparency false in
private theorem complexMetricHeat_commute_resolvent (t : ℝ) :
    Commute (complexMetricHeat g e t) (complexMetricResolvent g e) := by
  have hc := cfc_commute_cfc (DirichletHeatMultiplier.multiplier t)
    (fun r : ℝ => r) (complexMetricResolvent g e)
  rw [cfc_id' ℝ (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e).isSelfAdjoint] at hc
  exact hc

/-- Every genuine smooth input obeys the actual complex Hilbert-time Laplacian identity. -/
theorem complexMetricHeat_smooth_hasDerivAt (f : scalarAlgebra (E := E) (M := M))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => complexMetricHeat g e s
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f)))
      (complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (smoothInclusion g e (smoothLaplacian g f)))) t := by
  let w : Lp ℂ 2 (normalizedChartVolume g e) :=
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
      (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f))
  have hw : complexMetricResolvent g e w =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f) :=
    complexMetricResolvent_on_smooth g e f
  have hdiff : L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
      (smoothInclusion g e f) - w =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (smoothInclusion g e (smoothLaplacian g f)) := by
    dsimp only [w]
    rw [(L2ComplexCoordinates.ofReal (normalizedChartVolume g e)).map_sub]
    exact sub_sub_cancel _ _
  have hc := congrArg (fun A : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
      Lp ℂ 2 (normalizedChartVolume g e) => A w)
      (complexMetricHeat_commute_resolvent g e t).eq
  change complexMetricHeat g e t (complexMetricResolvent g e w) =
    complexMetricResolvent g e (complexMetricHeat g e t w) at hc
  have hdvalue : ((complexMetricResolvent g e - 1) * complexMetricHeat g e t) w =
      complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (smoothInclusion g e (smoothLaplacian g f))) := by
    calc
      _ = complexMetricResolvent g e (complexMetricHeat g e t w) -
          complexMetricHeat g e t w := rfl
      _ = complexMetricHeat g e t (complexMetricResolvent g e w) -
          complexMetricHeat g e t w := by rw [← hc]
      _ = complexMetricHeat g e t
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f)) -
          complexMetricHeat g e t w := by rw [hw]
      _ = complexMetricHeat g e t
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f) - w) :=
        ((complexMetricHeat g e t).map_sub _ _).symm
      _ = _ := congrArg (complexMetricHeat g e t) hdiff
  have hd := DirichletCFCHeatDerivative.hasDerivAt_heat_range
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e)
    (complexMetricResolvent_opNorm_le_one g e) ht w
  change HasDerivAt (fun s : ℝ => complexMetricHeat g e s (complexMetricResolvent g e w))
    (((complexMetricResolvent g e - 1) * complexMetricHeat g e t) w) t at hd
  rw [hw, hdvalue] at hd
  exact hd

/-- The SAME constructed real heat has the genuine Hilbert-time derivative on every smooth input. -/
theorem realMetricHeat_smooth_hasDerivAt (f : scalarAlgebra (E := E) (M := M))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => realMetricHeat g e s (smoothInclusion g e f))
      (realMetricHeat g e t (smoothInclusion g e (smoothLaplacian g f))) t := by
  have hd := (L2ComplexCoordinates.realPart (normalizedChartVolume g e)).hasFDerivAt.comp_hasDerivAt t
    (complexMetricHeat_smooth_hasDerivAt g e f ht)
  have he : ∀ (s : ℝ) (u : Lp ℝ 2 (normalizedChartVolume g e)),
      L2ComplexCoordinates.realPart (normalizedChartVolume g e)
        (complexMetricHeat g e s (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)) =
      realMetricHeat g e s u := by
    intro s u
    rw [← ofReal_realMetricHeat, L2ComplexCoordinates.realPart_ofReal]
  have hfun : (fun s : ℝ => L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e s
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f)))) =
      (fun s : ℝ => realMetricHeat g e s (smoothInclusion g e f)) :=
    funext fun s => he s _
  change HasDerivAt (fun s : ℝ => L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e s
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (smoothInclusion g e f))))
    (L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (smoothInclusion g e (smoothLaplacian g f))))) t at hd
  rw [hfun, he] at hd
  exact hd

end NumStability.Geometry.Manifold.RiemannianHeatCoreDerivative

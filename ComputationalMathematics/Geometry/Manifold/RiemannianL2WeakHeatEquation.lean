import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeatRegularization
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEnergyRange
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The actual positive-time L2 weak heat equation

The ordinary CFC hypotheses are supplied by
the actual geometric resolvent. Thus EVERY complex L2 heat orbit has the
proved positive-time Hilbert derivative. Actual inclusion/extraction derives
the SAME result for realMetricHeat, with derivative the already constructed
metricHeatWeakLaplacian. Genuine completed-energy and smooth-core dualities
then give the actual weak heat identities, for every energy test and every
genuine smooth scalar test.

No derivative, generator, energy-domain or weak-PDE profile is supplied.
The actual normalized measure, all original finite models including zero,
and all existing norms are retained. Pointwise spatial regularity, a classical
spatial PDE, entropy dissipation and LSI remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianL2WeakHeatEquation

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianHeatEnergyRange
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
local instance : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e

/-- The actual geometric producers discharge EVERY premise of the full complex L2 derivative. -/
theorem complexMetricHeat_hasDerivAt (u : Lp ℂ 2 (normalizedChartVolume g e))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => complexMetricHeat g e s u)
      ((complexMetricHeat g e t -
        DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t) u) t :=
  DirichletCFCHeatRegularization.hasDerivAt_heat_apply (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) ht u

/-- EVERY real L2 orbit has the actual constructed weak Laplacian as its Hilbert-time derivative. -/
theorem realMetricHeat_hasDerivAt (u : Lp ℝ 2 (normalizedChartVolume g e))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => realMetricHeat g e s u) (metricHeatWeakLaplacian g e t u) t := by
  have hd := (L2ComplexCoordinates.realPart (normalizedChartVolume g e)).hasFDerivAt.comp_hasDerivAt t
    (complexMetricHeat_hasDerivAt g e
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) ht)
  change HasDerivAt (fun s : ℝ => L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e s (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)))
    (L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) -
        DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u))) t at hd
  have hfun : (fun s : ℝ => L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e s (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u))) =
      (fun s : ℝ => realMetricHeat g e s u) := by
    funext s
    rw [← ofReal_realMetricHeat, L2ComplexCoordinates.realPart_ofReal]
  have hvalue : L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) -
        DirichletCFCHeatPreimage.preimageOperator (complexMetricResolvent g e) t
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)) =
      metricHeatWeakLaplacian g e t u := by
    rw [map_sub, ← ofReal_realMetricHeat, ← ofReal_metricHeatPreimage,
      L2ComplexCoordinates.realPart_ofReal, L2ComplexCoordinates.realPart_ofReal]
    rfl
  rw [hfun, hvalue] at hd
  exact hd

/-- The actual heat orbit solves the completed-energy weak equation against EVERY energy test. -/
theorem realMetricHeat_energy_test_hasDerivAt (u : Lp ℝ 2 (normalizedChartVolume g e))
    (w : energyHilbert g e) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => inner ℝ (realMetricHeat g e s u) (energyInclusion g e w))
      (-(inner ℝ (metricHeatEnergyLift g e t u) w -
        inner ℝ (energyInclusion g e (metricHeatEnergyLift g e t u)) (energyInclusion g e w))) t := by
  have hd : HasDerivAt (fun s : ℝ => inner ℝ (realMetricHeat g e s u) (energyInclusion g e w))
      (inner ℝ (metricHeatWeakLaplacian g e t u) (energyInclusion g e w)) t := by
    simpa only [inner_zero_right, zero_add] using
      (realMetricHeat_hasDerivAt g e u ht).inner ℝ (hasDerivAt_const t (energyInclusion g e w))
  apply hd.congr_deriv
  have hp := metricHeatEnergyLift_weak_pairing g e ht u w
  linarith

/-- Against EVERY genuine smooth test the derivative is paired with the SAME actual metric Laplacian. -/
theorem realMetricHeat_smooth_test_hasDerivAt (u : Lp ℝ 2 (normalizedChartVolume g e))
    (f : scalarAlgebra (E := E) (M := M)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => inner ℝ (realMetricHeat g e s u) (smoothInclusion g e f))
      (inner ℝ (realMetricHeat g e t u) (smoothInclusion g e (smoothLaplacian g f))) t := by
  have hd : HasDerivAt (fun s : ℝ => inner ℝ (realMetricHeat g e s u) (smoothInclusion g e f))
      (inner ℝ (metricHeatWeakLaplacian g e t u) (smoothInclusion g e f)) t := by
    simpa only [inner_zero_right, zero_add] using
      (realMetricHeat_hasDerivAt g e u ht).inner ℝ (hasDerivAt_const t (smoothInclusion g e f))
  exact hd.congr_deriv (metricHeatWeakLaplacian_smooth_test g e ht u f)

end NumStability.Geometry.Manifold.RiemannianL2WeakHeatEquation

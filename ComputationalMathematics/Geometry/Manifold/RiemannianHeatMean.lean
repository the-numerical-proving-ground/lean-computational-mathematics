import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCFixedVector
import ComputationalMathematics.Geometry.Manifold.RiemannianRealHeat
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Actual constant fixing and mean preservation for metric L2 heat

The actual resolvent identity on smooth functions, together with the actual
Laplacian of a constant, proves that the actual resolvent fixes the literal
unit L2 vector. Complexification transfers that equality. Genuine CFC fixed-
vector evaluation and Hermitian symmetry prove actual mean preservation.
The canonical real-heat producer supplies the same actual real restriction.
Integrability follows from actual probability volume and L2 membership. No
constant-fixing, mean, real-invariance or Markov profile is supplied. All finite
original model dimensions, including zero, retain their existing norms.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold ComplexConjugate

namespace NumStability.Geometry.Manifold.RiemannianHeatMean

open NumStability.MeasureTheory.Function
open NumStability.Analysis.InnerProductSpace.DirichletCFCFixedVector

section FiniteMeasure
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Every actual L2 vector on a finite measure is genuinely integrable. -/
theorem l2_integrable {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 μ) :
    Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp f)

/-- Pairing with the actual complex unit vector is the literal integral. -/
theorem inner_const_one_eq_integral (f : Lp ℂ 2 μ) :
    inner ℂ (Lp.const (2 : ℝ≥0∞) μ (1 : ℂ)) f = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℂ))] with x hx
  rw [hx]
  change inner ℂ (1 : ℂ) (f x) = f x
  simp only [RCLike.inner_apply, map_one, mul_one]

omit [IsFiniteMeasure μ] in
/-- Actual real inclusion commutes with the finite-measure integral. -/
theorem integral_ofReal (f : Lp ℝ 2 μ) :
    (∫ x, (L2ComplexCoordinates.ofReal μ f) x ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  have he : L2ComplexCoordinates.ofReal μ f =ᵐ[μ] fun x => (f x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
    change (Complex.ofRealCLM.compLpL 2 μ f) x = (f x : ℂ)
    exact hx
  rw [integral_congr_ae he]
  exact integral_complex_ofReal (μ := μ) (f := fun x : α => f x)

end FiniteMeasure

open RiemannianVolumeGluing RiemannianVolumeMass SmoothScalarDensity
open RiemannianSmoothL2Core RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianResolvent RiemannianComplexResolvent RiemannianL2Heat RiemannianRealHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- The actual real L2 unit of the actual normalized volume. -/
def realUnit : Lp ℝ 2 (normalizedChartVolume g e) :=
  Lp.const (2 : ℝ≥0∞) (normalizedChartVolume g e) (1 : ℝ)

/-- The actual complex L2 unit of the same normalized volume. -/
def complexUnit : Lp ℂ 2 (normalizedChartVolume g e) :=
  Lp.const (2 : ℝ≥0∞) (normalizedChartVolume g e) (1 : ℂ)

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine smooth unit inclusion is exactly the literal real L2 unit. -/
theorem smoothInclusion_one :
    smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M)) = realUnit g e := by
  have hi : smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M)) =ᵐ[
      normalizedChartVolume g e] fun _ : M => (1 : ℝ) := by
    change ContinuousMap.toLp (2 : ℝ≥0∞) (normalizedChartVolume g e) ℝ
      (1 : C(M, ℝ)) =ᵐ[normalizedChartVolume g e] fun _ : M => (1 : ℝ)
    exact ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := normalizedChartVolume g e)
      (𝕜 := ℝ) (1 : C(M, ℝ))
  apply Lp.ext
  filter_upwards [hi, Lp.coeFn_const (p := (2 : ℝ≥0∞))
    (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with x hx hc
  exact hx.trans hc.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse identity and genuine zero Laplacian of one prove unit fixing. -/
theorem metricResolvent_unit : metricResolvent g e (realUnit g e) = realUnit g e := by
  have hz : smoothLaplacian g (1 : scalarAlgebra (E := E) (M := M)) = 0 := by
    simpa only [one_smul] using smoothLaplacian_const g 1
  have h := metricResolvent_on_smooth g e (1 : scalarAlgebra (E := E) (M := M))
  rw [hz, map_zero, sub_zero, smoothInclusion_one g e] at h
  exact h

omit [T2Space M] in
/-- Actual real inclusion sends the literal real unit to the literal complex unit. -/
theorem ofReal_realUnit :
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realUnit g e) = complexUnit g e := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (realUnit g e),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := normalizedChartVolume g e) (c := (1 : ℝ)),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := normalizedChartVolume g e) (c := (1 : ℂ))]
      with x hf hr hc
  dsimp only [L2ComplexCoordinates.ofReal, realUnit, complexUnit] at *
  rw [hf, hr, hc]
  rfl

/-- The actual complex metric resolvent fixes its actual unit, with no supplied eigenvector law. -/
theorem complexMetricResolvent_unit :
    complexMetricResolvent g e (complexUnit g e) = complexUnit g e := by
  calc
    complexMetricResolvent g e (complexUnit g e) =
        complexMetricResolvent g e (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realUnit g e)) := by
      rw [ofReal_realUnit]
    _ = L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (metricResolvent g e (realUnit g e)) :=
      complexMetricResolvent_ofReal g e (realUnit g e)
    _ = L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realUnit g e) := by
      rw [metricResolvent_unit]
    _ = complexUnit g e := ofReal_realUnit g e

/-- Genuine CFC evaluation makes the actual nonnegative-time metric heat unital. -/
theorem complexMetricHeat_unit {t : ℝ} (ht : 0 ≤ t) :
    complexMetricHeat g e t (complexUnit g e) = complexUnit g e :=
  heat_fixed_vector (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e)
    (complexUnit g e) (complexMetricResolvent_unit g e) ht

/-- Hermitian heat and the actual unit-integral identity prove genuine mean preservation. -/
theorem complexMetricHeat_integral {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (normalizedChartVolume g e)) :
    (∫ x, (complexMetricHeat g e t f) x ∂normalizedChartVolume g e) =
      ∫ x, f x ∂normalizedChartVolume g e := by
  have h := inner_heat_eq_inner_of_fixed (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexUnit g e)
    (complexMetricResolvent_unit g e) ht f
  change inner ℂ (complexUnit g e) (complexMetricHeat g e t f) =
    inner ℂ (complexUnit g e) f at h
  simpa only [complexUnit, inner_const_one_eq_integral] using h

/-- The actual real metric heat also fixes the actual unit constant. -/
theorem realMetricHeat_unit {t : ℝ} (ht : 0 ≤ t) :
    realMetricHeat g e t (realUnit g e) = realUnit g e := by
  have hi : Function.Injective (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)) := by
    intro u v huv
    have h := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) huv
    simpa only [L2ComplexCoordinates.realPart_ofReal] using h
  apply hi
  rw [ofReal_realMetricHeat, ofReal_realUnit, complexMetricHeat_unit g e ht]

/-- Genuine real mean preservation follows from actual intertwining and actual complex mean preservation. -/
theorem realMetricHeat_integral {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    (∫ x, (realMetricHeat g e t f) x ∂normalizedChartVolume g e) =
      ∫ x, f x ∂normalizedChartVolume g e := by
  have h := complexMetricHeat_integral g e ht
    (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f)
  rw [← ofReal_realMetricHeat, integral_ofReal, integral_ofReal] at h
  exact Complex.ofReal_injective h


end NumStability.Geometry.Manifold.RiemannianHeatMean

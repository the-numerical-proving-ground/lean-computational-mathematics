import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Actual zero-dimensional singleton and exact metric volume

A zero-dimensional model is discrete; an actual charted space
over it is discrete, so preconnectedness makes the actual manifold subsingleton.
In the zero model every genuine finite basis has empty index. Its actual Gram
determinant and density are one, and its actual basis Haar measure has mass one
by its genuine parallelepiped normalization. The actual chart restriction law
then proves total metric volume exactly one, and both raw and normalized
constructed measures are the actual Dirac measure. Neither a probability nor
a mass-one/volume profile is assumed. Original model norms and charts remain.
-/
noncomputable section
set_option autoImplicit false
open Set Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace NumStability.Geometry.Manifold.ZeroDimensionalRiemannianVolume

section Singleton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [NormedSpace ℝ E] in
/-- Actual charted spaces over a zero model are discrete, and preconnected
ones are actual subsingletons. No singleton carrier is substituted. -/
theorem subsingleton_of_subsingleton_model [Subsingleton E] [PreconnectedSpace M] :
    Subsingleton M := by
  let : DiscreteTopology E := inferInstance
  let : DiscreteTopology M := ChartedSpace.discreteTopology E M
  exact subsingleton_of_preconnected_totallyDisconnected

/-- The actual zero-finrank model gives the genuine singleton conclusion
on every nonempty preconnected manifold (subsingleton even if empty). -/
theorem subsingleton_of_finrank_zero [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 0) : Subsingleton M := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  exact subsingleton_of_subsingleton_model (E := E) (M := M)
end Singleton

section Haar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The genuine basis-normalized zero-dimensional Euclidean Haar measure
has exact total mass one, by its actual positive parallelepiped. -/
theorem basis_addHaar_univ_one (e : Module.Basis ι ℝ E) : e.addHaar univ = 1 := by
  have hpar : _root_.parallelepiped e = univ := by
    simpa only [Module.Basis.coe_parallelepiped] using (e.parallelepiped.nonempty).eq_univ
  simpa only [hpar] using e.addHaar_self
end Haar

section Volume
open RiemannianVolumeGluing RiemannianVolumeMass MetricChartDensity ChartDensityChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

omit [FiniteDimensional ℝ E] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A genuine basis of the zero model has empty index, so the actual Gram
determinant and actual unoriented metric density are exactly one. -/
theorem metricChartDensity_eq_one (e : Module.Basis ι ℝ E) (a p : M) :
    metricChartDensity g e a p = 1 := by
  let : IsEmpty ι := ⟨fun i => (LinearIndependent.ne_zero i e.linearIndependent)
    (@Subsingleton.elim E inferInstance (e i) 0)⟩
  simp only [metricChartDensity, Matrix.det_isEmpty, Real.sqrt_one]

omit [FiniteDimensional ℝ E] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The literal inverse-chart density is also exactly one in dimension zero. -/
theorem coordinateDensity_eq_one (e : Module.Basis ι ℝ E) (a : M) (y : E) :
    coordinateDensity g e a y = 1 :=
  metricChartDensity_eq_one g e a ((chartAt E a).symm y)

omit [FiniteDimensional ℝ E] [PreconnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual chart-weighted measure has mass one: the true target is the
whole zero model, actual density is one, and actual basis Haar mass is one. -/
theorem localChartMeasure_univ_one (e : Module.Basis ι ℝ E) (a : M) :
    localChartMeasure g e a univ = 1 := by
  have ht : (chartAt E a).target = univ :=
    (show (chartAt E a).target.Nonempty from
      ⟨(chartAt E a) a, (chartAt E a).map_source (mem_chart_source E a)⟩).eq_univ
  rw [localChartMeasure_apply g e a univ MeasurableSet.univ]
  simp only [coordinateDensity_eq_one g e a, ENNReal.ofReal_one, Set.indicator_univ, one_mul]
  rw [ht, Measure.restrict_univ, lintegral_one]
  exact basis_addHaar_univ_one e

set_option backward.isDefEq.respectTransparency false in
/-- The actual glued metric volume has exact total mass one on the genuine
zero-dimensional preconnected manifold, by its true chart restriction law. -/
theorem chartVolume_univ_one (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (a : M) :
    chartVolume g e C univ = 1 := by
  let : Subsingleton M := subsingleton_of_subsingleton_model (E := E) (M := M)
  have hs : (chartAt E a).source = univ :=
    (show (chartAt E a).source.Nonempty from ⟨a, mem_chart_source E a⟩).eq_univ
  have h := chartVolume_restrict_chart g e C a
  rw [hs, Measure.restrict_univ, Measure.restrict_univ] at h
  rw [h]
  exact localChartMeasure_univ_one g e a

set_option backward.isDefEq.respectTransparency false in
/-- The actual unnormalized constructed zero-dimensional volume is Dirac,
using the proved exact mass rather than an assumed probability profile. -/
theorem chartVolume_eq_dirac (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (a : M) :
    chartVolume g e C = Measure.dirac a := by
  let : Subsingleton M := subsingleton_of_subsingleton_model (E := E) (M := M)
  apply Measure.ext
  intro S _hS
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, measure_empty]
  · rw [hS.eq_univ, chartVolume_univ_one g e C a, Measure.dirac_apply_of_mem (mem_univ a)]

variable [CompactSpace M]

/-- Every selected-cover actual metric volume has literal total mass one
at the zero-dimensional singleton endpoint. -/
theorem selectedChartVolume_univ_one (e : Module.Basis ι ℝ E) (a : M) :
    selectedChartVolume g e univ = 1 :=
  chartVolume_univ_one g e (selectedChartCover (E := E) (M := M)) a

set_option backward.isDefEq.respectTransparency false in
/-- Literal mass normalization leaves the actual zero-dimensional Dirac
volume unchanged, because the original density volume has exact mass one. -/
theorem normalizedChartVolume_eq_dirac (e : Module.Basis ι ℝ E) (a : M) :
    normalizedChartVolume g e = Measure.dirac a := by
  rw [normalizedChartVolume, selectedChartVolume_univ_one g e a, inv_one, one_smul]
  exact chartVolume_eq_dirac g e (selectedChartCover (E := E) (M := M)) a

omit [Subsingleton E] in
/-- The actual finrank-zero endpoint has exact selected density-volume mass
one, with no externally supplied singleton or probability structure. -/
theorem selectedChartVolume_univ_one_of_finrank_zero (e : Module.Basis ι ℝ E)
    (hdim : Module.finrank ℝ E = 0) (a : M) : selectedChartVolume g e univ = 1 := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  exact selectedChartVolume_univ_one g e a

omit [Subsingleton E] in
/-- The actual normalized volume at the zero-finrank singleton endpoint is
Dirac, derived from actual chart density and actual empty-dimensional Haar. -/
theorem normalizedChartVolume_eq_dirac_of_finrank_zero (e : Module.Basis ι ℝ E)
    (hdim : Module.finrank ℝ E = 0) (a : M) : normalizedChartVolume g e = Measure.dirac a := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  exact normalizedChartVolume_eq_dirac g e a

end Volume
end NumStability.Geometry.Manifold.ZeroDimensionalRiemannianVolume

import ComputationalMathematics.Source.MeasureConcentration.Sphere.NormalizedSphericalArea.Signature
import Mathlib.MeasureTheory.Measure.Map

/-!
# Proof of the properties of normalized spherical area

The surface measure induced by Lebesgue measure on the unit sphere is nonzero and
finite in every positive dimension. Its normalization is a probability measure
invariant under every linear isometry, and the measurable equivalence between the
two descriptions of the unit sphere transports the measure of every subset.
-/
noncomputable section
open MeasureTheory
namespace NumStability.HDP.Contract
open NumStability.HDP.Vector.Spherical
open NumStability.HDP.Metric.Sphere

theorem normalized_spherical_area : normalizedSphericalAreaStatement := by
  intro n hn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hraw : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n))))
  refine ⟨uniformUnitSphereMeasure_isProbabilityMeasure hn, ?_, ?_, ?_, ?_⟩
  · exact ⟨pos_iff_ne_zero.mpr hraw, measure_lt_top _ _⟩
  · intro A
    simp only [uniformUnitSphereMeasure, ProbabilityTheory.cond, Measure.restrict_univ,
      smul_apply, smul_eq_mul]
  · intro e
    exact map_uniformUnitSphereMeasure_unitSphereMap e
  · intro A
    exact (metricToNormSphere n).toMeasurableEquiv.measurableEmbedding.map_apply _ A

end NumStability.HDP.Contract

import ComputationalMathematics.Geometry.Manifold.Sphere.RoundVolume
import ComputationalMathematics.HDP.Metric.Sphere.Defs
import Mathlib.Probability.HasLaw

/-!
# Riemannian volume and the uniform law on the sphere

The normalized measure is formed from the actual induced round metric and
actual finite-chart volume. Its equality to canonical spherical probability
transports every full-law realization through the genuine carrier homeomorphism.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped Manifold ContDiff
namespace NumStability.HDP.Metric.Sphere.RiemannianVolume
open NumStability.Geometry.Manifold.RiemannianVolumeGluing
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.RoundVolume

/-- Literal normalized actual chart volume in ambient dimension d+1. -/
def riemannianUnitProbability (d : ℕ) :
    Measure (Metric.sphere (0 : Euclidean (d + 1)) 1) :=
  letI : Fact (Module.finrank ℝ (Euclidean (d + 1)) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  normalizedChartVolume (roundMetric (V := Euclidean (d + 1)) (d := d))
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).toBasis

/-- Actual normalized Riemannian volume equals the full canonical uniform law. -/
theorem riemannianUnitProbability_eq_uniform (d : ℕ) (hd : 1 ≤ d) :
    riemannianUnitProbability d =
      @NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1) := by
  let : Fact (Module.finrank ℝ (Euclidean (d + 1)) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  unfold riemannianUnitProbability
  rw [normalizedChartVolume_eq _ hd]
  simp only [NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure,
    ProbabilityTheory.cond, Measure.restrict_univ]

/-- The actual carrier homeomorphism preserves the full probability measure. -/
theorem metricToNormSphere_measurePreserving (d : ℕ) (hd : 1 ≤ d) :
    MeasurePreserving (metricToNormSphere (d + 1))
      (riemannianUnitProbability d) (unitArea (d + 1)) := by
  refine ⟨(metricToNormSphere (d + 1)).continuous.measurable, ?_⟩
  rw [riemannianUnitProbability_eq_uniform d hd]
  rfl

/-- Every realization of the uniform law on the Euclidean unit sphere gives the
normalized Riemannian law, on its original probability space. -/
theorem full_law_to_riemannian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (hd : 1 ≤ d)
    (X : Ω → RadiusSphere (Euclidean (d + 1)) 1)
    (hX : HasLaw X (unitArea (d + 1)) P) :
    HasLaw (fun o => (metricToNormSphere (d + 1)).symm (X o))
      (riemannianUnitProbability d) P := by
  let e := (metricToNormSphere (d + 1)).toMeasurableEquiv
  have h := MeasurePreserving.symm e (metricToNormSphere_measurePreserving d hd)
  exact h.hasLaw.fun_comp hX

end NumStability.HDP.Metric.Sphere.RiemannianVolume

import ComputationalMathematics.HDP.Vector.Spherical
import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Normalized area on the Euclidean unit sphere

For `n ≥ 1`, the surface measure on the unit sphere of `ℝⁿ` induced by Lebesgue
measure has finite positive total mass, and the uniform measure
`uniformUnitSphereMeasure` is this surface measure divided by its total mass. It is a
probability measure, invariant under every linear isometry of `ℝⁿ`. The normalized
area `unitArea` of an arbitrary subset of the unit sphere equals the uniform
measure of the corresponding set under the identification `metricToNormSphere` of
the two descriptions of the sphere. Dimension one, where the sphere has two points,
is included.
-/
noncomputable section
open MeasureTheory
namespace NumStability.HDP.Contract
open NumStability.HDP.Vector.Spherical
open NumStability.HDP.Metric.Sphere

/-- For every `n ≥ 1`: the uniform measure on the unit sphere is a probability
measure, the surface measure has finite positive mass, the uniform measure is the
normalized surface measure, it is invariant under every linear isometry, and
`unitArea` agrees with it on every subset. -/
def normalizedSphericalAreaStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    let raw : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      @uniformUnitSphereMeasure n
    IsProbabilityMeasure sigma ∧
    (0 < raw Set.univ ∧ raw Set.univ < ⊤) ∧
    (∀ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      sigma A = (raw Set.univ)⁻¹ * raw A) ∧
    (∀ e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Measure.map (unitSphereMap e) sigma = sigma) ∧
    (∀ A : Set (RadiusSphere (Euclidean n) 1),
      unitArea n A = sigma ((metricToNormSphere n) ⁻¹' A))

end NumStability.HDP.Contract

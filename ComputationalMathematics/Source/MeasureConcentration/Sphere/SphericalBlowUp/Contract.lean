import ComputationalMathematics.HDP.Metric.Sphere.Concentration
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphericalBlowUp.Signature

/-!
# Proof of the blow-up inequality on the sphere

The statement is the general blow-up inequality `sqrt_dimension_sphere_blowup` on
spheres of radius `√n`, valid for every subset, every nonnegative radius and every
positive dimension, with one absolute constant.
-/

namespace NumStability.HDP.Contract

/-- Blow-up of sets of at least half the area on the sphere of radius `√n`, for closed
chord-distance neighborhoods and normalized outer area. -/
theorem spherical_blow_up : sphericalBlowUpStatement :=
  NumStability.HDP.Metric.Sphere.Concentration.sqrt_dimension_sphere_blowup

end NumStability.HDP.Contract

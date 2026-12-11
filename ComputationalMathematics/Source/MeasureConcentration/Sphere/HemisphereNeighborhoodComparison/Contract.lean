import ComputationalMathematics.Source.MeasureConcentration.Sphere.HemisphereNeighborhoodComparison.Signature
import ComputationalMathematics.HDP.Metric.Sphere.HemisphereComparison

/-!
# Proof of the hemisphere neighborhood comparison

The general comparison with the first-coordinate hemisphere on spheres of arbitrary
positive radius, applied at radius `√n`, with areas converted to real numbers.
-/

noncomputable section
open MeasureTheory
open NumStability.HDP.Metric.Sphere

namespace NumStability.HDP.Contract.HemisphereNeighborhoodComparison

/-- Neighborhoods of every subset of at least half the outer area are at least as
large as the neighborhoods of the lower hemisphere. -/
theorem contract :
    NumStability.HDP.Contract.hemisphereNeighborhoodComparisonStatement := by
  intro n hn A hA t ht
  have hR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let : IsProbabilityMeasure (sqrtDimensionArea n hn) :=
    RadialScaling.area_probability hn (Real.sqrt n) hR
  have h := HemisphereComparison.radius_first_coordinate_half_area_comparison
    n hn (Real.sqrt n) hR A hA t ht
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

end NumStability.HDP.Contract.HemisphereNeighborhoodComparison

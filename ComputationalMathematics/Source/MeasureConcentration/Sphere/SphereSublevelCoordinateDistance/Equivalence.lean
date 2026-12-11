import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelCoordinateDistance.Signature
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelInvariantLaw.Signature
import ComputationalMathematics.HDP.Metric.LipschitzConstants

/-!
# Coordinate and metric formulations of the sphere sublevel bound

The coordinate chord distance equals the Euclidean distance on the sphere of radius
`√n`, so the coordinate Lipschitz constants and neighborhoods coincide with
`nonnegativeAdmissible` and `closedRadiusNeighborhood`. Hence the formulation in
explicit coordinates is equivalent to the formulation with the metric-space
Lipschitz constants and neighborhoods.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
namespace NumStability.HDP.Contract.SphereSublevelCoordinateDistance
/-- The sphere of radius `√n` in `ℝⁿ`. -/
private abbrev Point (n : ℕ) := RadiusSphere (Euclidean n) (Real.sqrt n)

theorem metric_distance (n : ℕ) (x y : Point n) :
    @dist _ (inferInstance : MetricSpace (Point n)).toPseudoMetricSpace.toDist x y =
      CoordinateDistance n x y := by
  change dist x.val y.val = _
  simpa only [CoordinateDistance, Real.dist_eq, sq_abs] using EuclideanSpace.dist_eq x.val y.val

theorem pseudometric_distance (n : ℕ) (x y : Point n) :
    @dist _ (inferInstance : PseudoMetricSpace (Point n)).toDist x y =
      CoordinateDistance n x y := by
  change dist x.val y.val = _
  simpa only [CoordinateDistance, Real.dist_eq, sq_abs] using EuclideanSpace.dist_eq x.val y.val

theorem admissible_eq (n : ℕ) (f : Point n → ℝ) :
    Admissible n f = nonnegativeAdmissible f := by
  ext L
  simp only [Admissible, nonnegativeAdmissible, Set.mem_ofPred_eq,
    Real.dist_eq, metric_distance]

theorem neighborhood_eq (n : ℕ) (A : Set (Point n)) (t : ℝ) :
    Neighborhood n A t = closedRadiusNeighborhood A t := by
  ext x
  simp only [Neighborhood, closedRadiusNeighborhood, Set.mem_ofPred_eq,
    pseudometric_distance]

theorem statement_equivalence : Statement.{u} ↔ SphereSublevelInvariantLaw.Statement.{u} := by
  simp only [Statement, SphereSublevelInvariantLaw.Statement, admissible_eq, neighborhood_eq]
  rfl

end NumStability.HDP.Contract.SphereSublevelCoordinateDistance

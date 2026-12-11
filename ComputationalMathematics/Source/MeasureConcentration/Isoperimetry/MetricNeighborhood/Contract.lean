import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.MetricNeighborhood.Signature

/-!
# Membership in closed metric neighborhoods

The characterization of membership in `closedRadiusNeighborhood` holds by
definition.
-/

namespace NumStability.HDP.Contract

/-- A point lies in the closed `t`-neighborhood of `A` iff it is within distance `t`
of a point of `A`. -/
theorem metric_neighborhood_membership : metricNeighborhoodMembershipStatement := by
  intro T _ A t _ x
  exact Iff.rfl

end NumStability.HDP.Contract

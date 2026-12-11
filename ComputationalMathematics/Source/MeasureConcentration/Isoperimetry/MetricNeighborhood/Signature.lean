import ComputationalMathematics.HDP.Metric.Neighborhood

/-!
# Closed metric neighborhoods

For a metric space `T`, a set `A ⊆ T` and a radius `t ≥ 0`, a point `x` belongs to the
closed `t`-neighborhood `closedRadiusNeighborhood A t` exactly when `dist x y ≤ t` for
some `y ∈ A`.
-/

namespace NumStability.HDP.Contract

/-- Membership in the closed `t`-neighborhood of a set, for `t ≥ 0`: `x` belongs to it
iff `dist x y ≤ t` for some `y ∈ A`. -/
def metricNeighborhoodMembershipStatement : Prop :=
  ∀ (T : Type) [MetricSpace T] (A : Set T) (t : ℝ), 0 ≤ t →
    ∀ x : T, x ∈ NumStability.HDP.Metric.closedRadiusNeighborhood A t ↔
      ∃ y ∈ A, dist x y ≤ t

end NumStability.HDP.Contract

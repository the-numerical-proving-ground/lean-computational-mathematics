import ComputationalMathematics.HDP.Metric.CoveringComparisons

/-!
# Exterior and internal covering numbers

This proof-free proposition records the positive-radius metric-space comparison
selected by the source-admission case. The two covering numbers use
extended-natural finite minima, with `⊤` when no finite cover exists. Exterior
centers range over the same ambient metric space as the set being covered.
-/

set_option autoImplicit false

open scoped NNReal

universe u

namespace NumStability.HDP.Contract

/-- numerical target for,. -/
def externalInternalCoveringNumericalTarget : Prop :=
  ∀ (T : Type u) [MetricSpace T] (K : Set T) (ε : ℝ≥0),
    0 < ε →
      Metric.externalCoveringNumber ε K ≤ Metric.coveringNumber ε K ∧
      Metric.coveringNumber ε K ≤ Metric.externalCoveringNumber (ε / 2) K

end NumStability.HDP.Contract

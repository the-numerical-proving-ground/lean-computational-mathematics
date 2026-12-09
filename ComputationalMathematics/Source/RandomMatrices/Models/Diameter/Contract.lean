import Mathlib.Topology.MetricSpace.Bounded

/-!
# Diameter convention

Characterizes the diameter of a subset of a metric space by the supremum
of its pairwise extended distances.
-/

namespace NumStability.HDP.Contract

open scoped ENNReal

/-- The supremum of extended distances between points of a set. -/
noncomputable def pairwiseDistanceSupremum
    {T : Type*} [MetricSpace T] (K : Set T) : ℝ≥0∞ :=
  sSup (Set.image2 edist K K)

/-- The pairwise-distance supremum equals the extended diameter. It vanishes
for the empty set and is infinite for an unbounded set. -/
theorem diameter_definition
    {T : Type*} [MetricSpace T] (K : Set T) :
    pairwiseDistanceSupremum K = Metric.ediam K ∧
      pairwiseDistanceSupremum (∅ : Set T) = 0 ∧
      (¬Bornology.IsBounded K → pairwiseDistanceSupremum K = ⊤) := by
  have hformula (S : Set T) : pairwiseDistanceSupremum S = Metric.ediam S := by
    exact (Metric.ediam_eq_sSup S).symm
  refine ⟨hformula K, ?_, ?_⟩
  · rw [hformula]
    exact Metric.ediam_empty
  · intro hK
    rw [hformula]
    exact Metric.ediam_of_unbounded hK

end NumStability.HDP.Contract

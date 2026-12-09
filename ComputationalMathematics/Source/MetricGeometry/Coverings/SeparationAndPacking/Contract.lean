import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Separation And Packing specification

Candidate source-correspondence wrapper for separated sets and packing numbers.
The packing-number codomain is subject to the semantic audit.
-/

open Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

/-- Candidate contract for,
metric separation and the associated packing number. -/
theorem separation_and_packing {T : Type*} [MetricSpace T]
    {K N : Set T} {ε : ℝ≥0} :
    (Metric.IsSeparated ε N ↔
      ∀ x ∈ N, ∀ y ∈ N, x ≠ y → (ε : ℝ) < dist x y) ∧
    Metric.packingNumber ε K =
      ⨆ (C : Set T) (_ : C ⊆ K) (_ : Metric.IsSeparated ε C), C.encard := by
  constructor
  · simp [Metric.IsSeparated, Set.Pairwise, edist_dist]
  · rfl

end NumStability.HDP.Contract

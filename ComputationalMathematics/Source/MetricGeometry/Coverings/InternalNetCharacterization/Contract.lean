import Mathlib.Topology.MetricSpace.Cover

/-!
# Internal Net Characterization specification

Source-correspondence wrapper for internal epsilon-nets and their equivalent
closed-ball covering characterization. The public contract spells out the
source quantifiers, while the proof reuses Mathlib's `Metric.IsCover` and
`Metric.isCover_iff_subset_iUnion_closedBall`.
-/

open Set
open scoped NNReal

namespace NumStability.HDP.Contract

/--  an
epsilon-net lies in the covered set, covers every point within epsilon, and
equivalently covers the set by closed epsilon-balls centered in the net.
The source assumes a positive radius; this characterization also holds at
radius zero. -/
theorem internal_net_characterization {T : Type*} [MetricSpace T]
    {K N : Set T} {ε : ℝ≥0} :
    (N ⊆ K ∧ ∀ x ∈ K, ∃ x₀ ∈ N, dist x x₀ ≤ ε) ↔
      (N ⊆ K ∧ K ⊆ ⋃ y ∈ N, Metric.closedBall y ε) := by
  rw [← Metric.isCover_iff_subset_iUnion_closedBall]
  simp [Metric.IsCover, SetRel.IsCover, edist_dist]

end NumStability.HDP.Contract

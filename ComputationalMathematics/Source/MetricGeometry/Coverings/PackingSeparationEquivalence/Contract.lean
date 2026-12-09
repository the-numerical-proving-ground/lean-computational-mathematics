import ComputationalMathematics.HDP.Metric.Packing

/-!
# Packing Separation Equivalence specification

Packing by closed half-radius balls in real normed spaces and a two-point
metric-space counterexample.
-/

open Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

/--  among
subsets of `K`, `ε`-separated center sets are exactly the center sets whose
closed `ε / 2`-balls are pairwise disjoint. In addition to the source's
positive-radius setting, this normed-space equivalence holds at radius zero. -/
theorem packing_separation_equivalence_a
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K N : Set E} {ε : ℝ≥0} :
    (N ⊆ K ∧ Metric.IsSeparated ε N) ↔
      N ⊆ K ∧
        N.Pairwise fun x y ↦
          Disjoint (Metric.closedBall x ((ε : ℝ) / 2))
            (Metric.closedBall y ((ε : ℝ) / 2)) :=
  and_congr_right fun _ ↦
    NumStability.HDP.Metric.isSeparated_iff_pairwise_disjoint_closedBall

/-- The two-point subspace `{0, 1}` of the real line, used for the general
metric-space counterexample in. -/
abbrev PackingSeparationTwoPointMetric : Type := {x : ℝ // x = 0 ∨ x = 1}

private def packingSeparationLeft : PackingSeparationTwoPointMetric := ⟨0, Or.inl rfl⟩
private def packingSeparationRight : PackingSeparationTwoPointMetric := ⟨1, Or.inr rfl⟩

private theorem packingSeparation_closedBall_left :
    Metric.closedBall packingSeparationLeft (1 / 2 : ℝ) = {packingSeparationLeft} := by
  ext x
  rcases x.property with hx | hx
  · have : x = packingSeparationLeft := Subtype.ext hx
    subst x
    simp
  · have : x = packingSeparationRight := Subtype.ext hx
    subst x
    simp [packingSeparationLeft, packingSeparationRight, Metric.mem_closedBall, Subtype.dist_eq]
    norm_num

private theorem packingSeparation_closedBall_right :
    Metric.closedBall packingSeparationRight (1 / 2 : ℝ) = {packingSeparationRight} := by
  ext x
  rcases x.property with hx | hx
  · have : x = packingSeparationLeft := Subtype.ext hx
    subst x
    simp [packingSeparationLeft, packingSeparationRight, Metric.mem_closedBall, Subtype.dist_eq]
    norm_num
  · have : x = packingSeparationRight := Subtype.ext hx
    subst x
    simp

/--  in the
two-point metric subspace `{0, 1}`, the closed half-radius balls around the
two points are disjoint at `ε = 1`, although the two-point center set is not
`1`-separated. Thus the normed-space characterization fails for a general
metric space. -/
theorem packing_separation_equivalence_b :
    Disjoint (Metric.closedBall packingSeparationLeft (1 / 2 : ℝ))
        (Metric.closedBall packingSeparationRight (1 / 2 : ℝ)) ∧
      ¬ Metric.IsSeparated (1 : ℝ≥0)
        ({packingSeparationLeft, packingSeparationRight} : Set PackingSeparationTwoPointMetric) := by
  constructor
  · rw [packingSeparation_closedBall_left, packingSeparation_closedBall_right]
    exact Set.disjoint_singleton.mpr (by simp [packingSeparationLeft, packingSeparationRight])
  · simp [Metric.IsSeparated, Set.Pairwise, packingSeparationLeft, packingSeparationRight,
      edist_dist, Subtype.dist_eq, Real.dist_eq]

/-- Combined source contract for both parts of.
Part (a) also includes the zero-radius extension; the metric counterexample
in part (b) retains its concrete positive radius. -/
theorem packing_separation_equivalence
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K N : Set E} {ε : ℝ≥0} :
    ((N ⊆ K ∧ Metric.IsSeparated ε N) ↔
      N ⊆ K ∧
        N.Pairwise fun x y ↦
          Disjoint (Metric.closedBall x ((ε : ℝ) / 2))
            (Metric.closedBall y ((ε : ℝ) / 2))) ∧
    (Disjoint (Metric.closedBall packingSeparationLeft (1 / 2 : ℝ))
        (Metric.closedBall packingSeparationRight (1 / 2 : ℝ)) ∧
      ¬ Metric.IsSeparated (1 : ℝ≥0)
        ({packingSeparationLeft, packingSeparationRight} : Set PackingSeparationTwoPointMetric)) :=
  ⟨packing_separation_equivalence_a, packing_separation_equivalence_b⟩

end NumStability.HDP.Contract

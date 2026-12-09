import Mathlib.Topology.MetricSpace.Cover

/-!
# Maximal separated subsets

Source-correspondence wrapper for the footnote.
-/

open Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

/--  the footnote following
an `ε`-separated subset of `K` is maximal precisely when adding
any new point of `K` destroys the separation property. The characterization
also holds at zero radius, beyond the source's positive-radius context. -/
theorem maximal_separated_definition {T : Type*} [MetricSpace T]
    {K N : Set T} {ε : ℝ≥0} :
    Maximal (fun M : Set T ↦ M ⊆ K ∧ Metric.IsSeparated ε M) N ↔
      (N ⊆ K ∧ Metric.IsSeparated ε N) ∧
        ∀ x ∈ K, x ∉ N → ¬ Metric.IsSeparated ε (insert x N) := by
  let P : Set T → Prop := fun M ↦ M ⊆ K ∧ Metric.IsSeparated ε M
  have hP : ∀ ⦃S U : Set T⦄, P U → S ⊆ U → P S := by
    intro S U hU hSU
    exact ⟨hSU.trans hU.1, Metric.IsSeparated.subset hSU hU.2⟩
  rw [Set.maximal_iff_forall_insert hP]
  constructor
  · rintro ⟨hN, hmax⟩
    refine ⟨hN, fun x hxK hxN hxsep ↦ ?_⟩
    exact hmax x hxN ⟨Set.insert_subset hxK hN.1, hxsep⟩
  · rintro ⟨hN, hmax⟩
    refine ⟨hN, fun x hxN hxinsert ↦ ?_⟩
    exact hmax x (hxinsert.1 (Set.mem_insert x N)) hxN hxinsert.2

/-- Positive-radius source correspondence for the footnote,
with the scale domain inherited. The broader characterization
`maximal_separated_definition` remains available at zero radius. -/
theorem maximal_separated_positive_definition {T : Type*} [MetricSpace T]
    {K N : Set T} {ε : ℝ≥0} (_hε : 0 < ε) :
    Maximal (fun M : Set T ↦ M ⊆ K ∧ Metric.IsSeparated ε M) N ↔
      (N ⊆ K ∧ Metric.IsSeparated ε N) ∧
        ∀ x ∈ K, x ∉ N → ¬ Metric.IsSeparated ε (insert x N) :=
  maximal_separated_definition

end NumStability.HDP.Contract

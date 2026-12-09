/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionMinimizerRegularity
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionCornerStates
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Genuine minimizing feet at actual label boundaries

Closed hitting sets and the actual threshold regions give minimizing feet on
both sides of a label at either boundary. A descending original corner cannot
itself minimize, by its opposite one-sided slope inequalities. Its two label
boundaries therefore coincide and possess distinct minimizing feet. This is
actual shock geometry, without a propagation-speed or Rankine-Hugoniot claim.
-/

noncomputable section
open Set

namespace NumStability

private theorem minimizingFeet_bracket_of_regions {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time boundary : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hleft : ∀ x < boundary, burgersFiniteActionFoot old origin width x time ≤ label)
    (hright : ∀ x, boundary < x → label ≤ burgersFiniteActionFoot old origin width x time) :
    (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width boundary time, y ≤ label) ∧
      (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width boundary time, label ≤ y) := by
  constructor
  · have hc := burgersFiniteActionMinimizingFeet_isClosed_hit
      old origin width time hwidth htime (Iic label) isClosed_Iic
    have hsub : Iio boundary ⊆ {x : ℝ | ∃ y ∈
        burgersFiniteActionMinimizingFeet old origin width x time, y ∈ Iic label} := by
      intro x hx
      exact ⟨_, burgersFiniteActionFoot_mem_minimizingFeet old origin width x time,
        hleft x hx⟩
    exact closure_minimal hsub hc (by rw [closure_Iio]; exact le_refl boundary)
  · have hc := burgersFiniteActionMinimizingFeet_isClosed_hit
      old origin width time hwidth htime (Ici label) isClosed_Ici
    have hsub : Ioi boundary ⊆ {x : ℝ | ∃ y ∈
        burgersFiniteActionMinimizingFeet old origin width x time, y ∈ Ici label} := by
      intro x hx
      exact ⟨_, burgersFiniteActionFoot_mem_minimizingFeet old origin width x time,
        hright x hx⟩
    exact closure_minimal hsub hc (by rw [closure_Ioi]; exact le_refl boundary)

theorem burgersFiniteActionLabelLeft_minimizers_bracket {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelLeft old origin width label time) time, y ≤ label) ∧
      (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelLeft old origin width label time) time, label ≤ y) := by
  apply minimizingFeet_bracket_of_regions old origin width label time _ hwidth htime
  · intro x hx
    exact ((burgersFiniteActionLabelBoundaries_regions
      old origin width label time x hwidth htime).1 hx).le
  · intro x hx
    exact (burgersFiniteActionLabelBoundaries_regions
      old origin width label time x hwidth htime).2.1 hx

theorem burgersFiniteActionLabelRight_minimizers_bracket {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelRight old origin width label time) time, y ≤ label) ∧
      (∃ y ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelRight old origin width label time) time, label ≤ y) := by
  apply minimizingFeet_bracket_of_regions old origin width label time _ hwidth htime
  · intro x hx
    exact (burgersFiniteActionLabelBoundaries_regions
      old origin width label time x hwidth htime).2.2.1 hx
  · intro x hx
    exact ((burgersFiniteActionLabelBoundaries_regions
      old origin width label time x hwidth htime).2.2.2 hx).le

theorem burgersFiniteAction_descendingFace_not_minimizing {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (htime : 0 < time)
    (hdescending : burgersActionState old (j.val + 1) < burgersActionState old j.val) :
    burgersActionFace origin width j.val ∉
      burgersFiniteActionMinimizingFeet old origin width x time := by
  intro hmin
  have hb := burgersFiniteAction_minimizingFace_state_bounds
    old origin width x time j hwidth htime hmin
  exact (not_le_of_gt hdescending) (hb.1.trans hb.2)

/-- A descending original jump always has one coincident boundary with
strictly bracketing, distinct actual minimizing feet, even after interactions. -/
theorem burgersFiniteAction_descendingFace_shock_minimizers {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time : ℝ) (j : Fin (N + 1))
    (hwidth : 0 < width) (htime : 0 < time)
    (hdescending : burgersActionState old (j.val + 1) < burgersActionState old j.val) :
    burgersFiniteActionLabelLeft old origin width
        (burgersActionFace origin width j.val) time =
      burgersFiniteActionLabelRight old origin width
        (burgersActionFace origin width j.val) time ∧
    ∃ y z, y ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelLeft old origin width
          (burgersActionFace origin width j.val) time) time ∧
      z ∈ burgersFiniteActionMinimizingFeet old origin width
        (burgersFiniteActionLabelLeft old origin width
          (burgersActionFace origin width j.val) time) time ∧
      y < burgersActionFace origin width j.val ∧
      burgersActionFace origin width j.val < z := by
  let a := burgersActionFace origin width j.val
  let L := burgersFiniteActionLabelLeft old origin width a time
  let R := burgersFiniteActionLabelRight old origin width a time
  have hn (x : ℝ) : a ∉ burgersFiniteActionMinimizingFeet old origin width x time :=
    burgersFiniteAction_descendingFace_not_minimizing old origin width x time j
      hwidth htime hdescending
  have hLR : L = R := by
    apply le_antisymm (burgersFiniteActionLabelBoundaries_ordered
      old origin width a time hwidth.le htime)
    by_contra hnot
    have hlt : L < R := lt_of_not_ge hnot
    have hp := burgersFiniteActionEvolution_label_plateau
      old origin width a time ((L + R) / 2) hwidth.le htime (by linarith) (by linarith)
    have hm := burgersFiniteActionFoot_mem_minimizingFeet
      old origin width ((L + R) / 2) time
    rw [hp.1] at hm
    exact hn _ hm
  obtain ⟨⟨y, hy, hya⟩, ⟨z, hz, haz⟩⟩ :=
    burgersFiniteActionLabelLeft_minimizers_bracket old origin width a time hwidth.le htime
  refine ⟨hLR, y, z, hy, hz, lt_of_le_of_ne hya ?_, lt_of_le_of_ne haz ?_⟩
  · intro heq
    subst y
    exact hn L hy
  · intro heq
    rw [← heq] at hz
    exact hn L hz

end NumStability

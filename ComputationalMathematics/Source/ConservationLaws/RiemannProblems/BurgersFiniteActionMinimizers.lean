/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionBounds
import Mathlib.Topology.Order.Compact

/-!
# All real minimizing feet of the actual finite Burgers action

Strict quadratic convexity on each original affine segment proves that every
global minimizer is one of the existing clamped candidates. The fixed selected
foot is therefore largest among all real global minimizers, not merely among
the finite candidate indices. The actual minimizing-foot set is finite and
compact, and every one of its feet obeys the existing analytic displacement
bound. No change is made to the actual field or its tie rule.

These are minimizer geometry facts, not a wave-propagation bound or a Godunov
flux identity. The analytic bound K is not identified with encountered speed S.
-/

noncomputable section
open Set

namespace NumStability

private theorem actionSegment_midpoint {N : ℕ} (origin width y z : ℝ)
    (k : Fin (N + 2)) (hy : burgersActionSegment origin width k y)
    (hz : burgersActionSegment origin width k z) :
    burgersActionSegment origin width k ((y + z) / 2) := by
  intro j
  constructor
  · intro hj
    linarith [(hy j).1 hj, (hz j).1 hj]
  · intro hj
    linarith [(hy j).2 hj, (hz j).2 hj]

private theorem globalMin_same_segment_eq {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time y z : ℝ) (htime : 0 < time)
    (k : Fin (N + 2)) (hy : burgersActionSegment origin width k y)
    (hz : burgersActionSegment origin width k z)
    (hminy : ∀ r, burgersAction old origin width x time y ≤
      burgersAction old origin width x time r)
    (hminz : ∀ r, burgersAction old origin width x time z ≤
      burgersAction old origin width x time r) : y = z := by
  let m := (y + z) / 2
  have hm := actionSegment_midpoint origin width y z k hy hz
  have hequal := le_antisymm (hminz y) (hminy z)
  have hzid := (eq_div_iff (by positivity : 2 * time ≠ 0)).mp
    (burgersAction_completeSquare old origin width x time htime k z y hz hy)
  rw [hequal, sub_self, zero_mul] at hzid
  have hmidid := (eq_div_iff (by positivity : 2 * time ≠ 0)).mp
    (burgersAction_completeSquare old origin width x time htime k m y hm hy)
  have hmid : 0 ≤ (m - (x - old k * time)) ^ 2 - (y - (x - old k * time)) ^ 2 := by
    rw [← hmidid]
    exact mul_nonneg (sub_nonneg.mpr (hminy m)) (by positivity)
  have hsq : (y - z) ^ 2 = 0 := by
    dsimp [m] at hmid
    nlinarith [sq_nonneg (y - z)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every true global minimizing real foot is one of the actual finite
clamped candidates, including either supplied constant tail. -/
theorem burgersAction_global_min_eq_clampedFoot {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time y : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hmin : ∀ z, burgersAction old origin width x time y ≤
      burgersAction old origin width x time z) :
    ∃ k : Fin (N + 2), y = burgersClampedFoot old origin width x time k := by
  obtain ⟨k, hy⟩ := burgersActionSegment_cover origin width hwidth y
  let c := burgersClampedFoot old origin width x time k
  have hc : burgersActionSegment origin width k c :=
    burgersClampedFoot_mem old origin width x time hwidth k
  have hcle : burgersAction old origin width x time c ≤
      burgersAction old origin width x time y :=
    burgersActionCandidate_le old origin width x time hwidth htime k y hy
  have hminc (z : ℝ) : burgersAction old origin width x time c ≤
      burgersAction old origin width x time z := hcle.trans (hmin z)
  exact ⟨k, globalMin_same_segment_eq old origin width x time y c htime k hy hc hmin hminc⟩

theorem burgersFiniteActionFoot_largest_global_min {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time y : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hmin : ∀ z, burgersAction old origin width x time y ≤
      burgersAction old origin width x time z) :
    y ≤ burgersFiniteActionFoot old origin width x time := by
  obtain ⟨k, hk⟩ := burgersAction_global_min_eq_clampedFoot
    old origin width x time y hwidth htime hmin
  have hcost : burgersActionCandidate old origin width x time k =
      burgersActionCandidate old origin width x time
        (burgersFiniteActionMinIndex old origin width x time) := by
    apply le_antisymm
    · simpa only [burgersActionCandidate, ← hk, burgersFiniteActionFoot] using
        hmin (burgersFiniteActionFoot old origin width x time)
    · exact burgersFiniteActionMinIndex_min old origin width x time k
  rw [hk]
  exact burgersFiniteActionFoot_largest_candidate old origin width x time k hcost

/-- Real feet attaining the SAME actual selected action value. At positive
time and nonnegative width these are exactly all global real minimizers. -/
def burgersFiniteActionMinimizingFeet {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) : Set ℝ :=
  {y | burgersAction old origin width x time y =
    burgersFiniteActionPotential old origin width x time}

theorem burgersFiniteActionFoot_mem_minimizingFeet {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) :
    burgersFiniteActionFoot old origin width x time ∈
      burgersFiniteActionMinimizingFeet old origin width x time := rfl

theorem burgersFiniteActionMinimizingFeet_iff_global_min {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time y : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    y ∈ burgersFiniteActionMinimizingFeet old origin width x time ↔
      ∀ z, burgersAction old origin width x time y ≤
        burgersAction old origin width x time z := by
  constructor
  · intro hy z
    change burgersAction old origin width x time y =
      burgersFiniteActionPotential old origin width x time at hy
    rw [hy]
    exact burgersFiniteActionFoot_global_min old origin width x time hwidth htime z
  · intro hy
    exact le_antisymm (hy (burgersFiniteActionFoot old origin width x time))
      (burgersFiniteActionFoot_global_min old origin width x time hwidth htime y)

theorem burgersFiniteActionMinimizingFeet_finite {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    (burgersFiniteActionMinimizingFeet old origin width x time).Finite := by
  apply (Set.finite_range (fun k : Fin (N + 2) =>
    burgersClampedFoot old origin width x time k)).subset
  intro y hy
  obtain ⟨k, hk⟩ := burgersAction_global_min_eq_clampedFoot old origin width x time y
    hwidth htime ((burgersFiniteActionMinimizingFeet_iff_global_min
      old origin width x time y hwidth htime).mp hy)
  exact ⟨k, hk.symm⟩

theorem burgersFiniteActionMinimizingFeet_isCompact {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    IsCompact (burgersFiniteActionMinimizingFeet old origin width x time) :=
  (burgersFiniteActionMinimizingFeet_finite old origin width x time hwidth htime).isCompact

theorem burgersFiniteActionFoot_isGreatest {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    IsGreatest (burgersFiniteActionMinimizingFeet old origin width x time)
      (burgersFiniteActionFoot old origin width x time) := by
  refine ⟨burgersFiniteActionFoot_mem_minimizingFeet old origin width x time, ?_⟩
  intro y hy
  exact burgersFiniteActionFoot_largest_global_min old origin width x time y hwidth htime
    ((burgersFiniteActionMinimizingFeet_iff_global_min
      old origin width x time y hwidth htime).mp hy)

theorem burgersFiniteActionMinimizingFeet_sSup {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    sSup (burgersFiniteActionMinimizingFeet old origin width x time) =
      burgersFiniteActionFoot old origin width x time :=
  (burgersFiniteActionFoot_isGreatest old origin width x time hwidth htime).isLUB.csSup_eq
    ⟨_, burgersFiniteActionFoot_mem_minimizingFeet old origin width x time⟩

/-- Every real minimizer, including tied alternatives, obeys the analytic
cone bound. This makes no assertion about actual encountered wave speeds. -/
theorem burgersFiniteActionMinimizingFeet_displacement_le {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time y : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hy : y ∈ burgersFiniteActionMinimizingFeet old origin width x time) :
    |x - y| ≤ burgersPrimitiveBound old * time := by
  exact quadraticAction_minimizer_displacement_le (burgersInitialPrimitive old origin width)
    (burgersPrimitiveBound old) time x y (burgersPrimitiveBound_nonneg old) htime
    (fun z r => burgersInitialPrimitive_abs_sub_le old origin width z r)
    ((burgersFiniteActionMinimizingFeet_iff_global_min
      old origin width x time y hwidth htime).mp hy)

end NumStability

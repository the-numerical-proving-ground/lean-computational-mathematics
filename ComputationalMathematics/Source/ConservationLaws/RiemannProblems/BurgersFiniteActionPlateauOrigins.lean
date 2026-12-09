/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionLabelBoundaries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Open foot plateaus originate at actual nonzero initial jumps

At any label where the actual initial primitive is differentiable, Fermat's
theorem permits that label to minimize only at one observation at a fixed
positive time. Its two label boundaries therefore coincide. A face with zero
jump contributes the zero hinge, so this also covers equal-state interfaces.
Every nonempty open plateau must consequently originate at one of the finite
nonzero initial jumps. No full wave genealogy or speed-bound theorem is claimed.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace NumStability

theorem burgersInitialPrimitive_hasDerivAt_of_no_jump {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label : ℝ)
    (hzero : ∀ j : Fin (N + 1), label = burgersActionFace origin width j.val →
      burgersActionState old (j.val + 1) = burgersActionState old j.val) :
    HasDerivAt (burgersInitialPrimitive old origin width)
      (burgersFiniteActionInitialData old origin width label) label := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      HasDerivAt (fun y : ℝ =>
        (burgersActionState old (j + 1) - burgersActionState old j) *
          max (y - burgersActionFace origin width j) 0)
        ((burgersActionState old (j + 1) - burgersActionState old j) *
          (if label < burgersActionFace origin width j then 0 else 1)) label := by
    by_cases heq : label = burgersActionFace origin width j
    · have hz : burgersActionState old (j + 1) - burgersActionState old j = 0 :=
        sub_eq_zero.mpr (hzero ⟨j, Finset.mem_range.mp hj⟩ heq)
      simpa only [hz, zero_mul] using hasDerivAt_const label (0 : ℝ)
    · by_cases hlt : label < burgersActionFace origin width j
      · rw [ite_eq_left hlt, mul_zero]
        apply (hasDerivAt_const label (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [eventually_lt_nhds hlt] with y hy
        rw [max_eq_right (sub_nonpos.mpr hy.le), mul_zero]
      · have hgt : burgersActionFace origin width j < label :=
          lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        rw [ite_eq_right hlt, mul_one]
        have hd := ((hasDerivAt_id label).sub_const
          (burgersActionFace origin width j)).const_mul
            (burgersActionState old (j + 1) - burgersActionState old j)
        change HasDerivAt (fun y : ℝ =>
          (burgersActionState old (j + 1) - burgersActionState old j) *
            (y - burgersActionFace origin width j))
          ((burgersActionState old (j + 1) - burgersActionState old j) * 1) label at hd
        have hd' : HasDerivAt (fun y : ℝ =>
            (burgersActionState old (j + 1) - burgersActionState old j) *
              (y - burgersActionFace origin width j))
            (burgersActionState old (j + 1) - burgersActionState old j) label := by
          simpa only [mul_one] using hd
        apply hd'.congr_of_eventuallyEq
        filter_upwards [eventually_gt_nhds hgt] with y hy
        rw [max_eq_left (sub_nonneg.mpr hy.le)]
  have hsum := HasDerivAt.sum hterm
  have hbase := ((hasDerivAt_id label).sub_const origin).const_mul (burgersActionState old 0)
  change HasDerivAt (fun y : ℝ => burgersActionState old 0 * (y - origin))
    (burgersActionState old 0 * 1) label at hbase
  have hfun : ((fun y : ℝ => burgersActionState old 0 * (y - origin)) +
      ∑ j ∈ Finset.range (N + 1), fun y : ℝ =>
        (burgersActionState old (j + 1) - burgersActionState old j) *
          max (y - burgersActionFace origin width j) 0) =
      burgersInitialPrimitive old origin width := by
    funext y
    simp only [Pi.add_apply, Finset.sum_apply, burgersInitialPrimitive]
  have hproof := hbase.add hsum
  rw [hfun] at hproof
  simpa only [burgersFiniteActionInitialData, mul_one] using hproof

/-- Actual stationarity at a differentiable minimizing label fixes its
observation. This is derived from the global action minimum itself. -/
theorem burgersFiniteAction_minimizingLabel_observation_eq {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time x slope : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hmin : label ∈ burgersFiniteActionMinimizingFeet old origin width x time)
    (hslope : HasDerivAt (burgersInitialPrimitive old origin width) slope label) :
    x = label + slope * time := by
  have ha : HasDerivAt (burgersAction old origin width x time)
      (slope - (x - label) / time) label := by
    convert hslope.add
      ((((hasDerivAt_const label x).sub (hasDerivAt_id label)).pow 2).div_const (2 * time)) using 1
    try rfl
    try simp only [Pi.sub_apply, id_eq]
    field_simp [htime.ne']
    ring
  have hlocal : IsLocalMin (burgersAction old origin width x time) label :=
    Eventually.of_forall ((burgersFiniteActionMinimizingFeet_iff_global_min
      old origin width x time label hwidth htime).mp hmin)
  have hz := hlocal.hasDerivAt_eq_zero ha
  have hd : slope = (x - label) / time := by linarith
  have hm := (eq_div_iff htime.ne').mp hd
  linarith

theorem burgersFiniteActionLabelBoundaries_eq_of_hasDerivAt {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time slope : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hslope : HasDerivAt (burgersInitialPrimitive old origin width) slope label) :
    burgersFiniteActionLabelLeft old origin width label time =
      burgersFiniteActionLabelRight old origin width label time := by
  let L := burgersFiniteActionLabelLeft old origin width label time
  let R := burgersFiniteActionLabelRight old origin width label time
  have horder : L ≤ R := burgersFiniteActionLabelBoundaries_ordered old origin width label time hwidth htime
  by_contra hne
  have hlt : L < R := lt_of_le_of_ne horder hne
  let x₁ := (2 * L + R) / 3
  let x₂ := (L + 2 * R) / 3
  have h₁ := (burgersFiniteActionEvolution_label_plateau old origin width label time x₁ hwidth htime
    (by dsimp [x₁]; linarith) (by dsimp [x₁]; linarith)).1
  have h₂ := (burgersFiniteActionEvolution_label_plateau old origin width label time x₂ hwidth htime
    (by dsimp [x₂]; linarith) (by dsimp [x₂]; linarith)).1
  have hm₁ : label ∈ burgersFiniteActionMinimizingFeet old origin width x₁ time := by
    simpa only [h₁] using burgersFiniteActionFoot_mem_minimizingFeet old origin width x₁ time
  have hm₂ : label ∈ burgersFiniteActionMinimizingFeet old origin width x₂ time := by
    simpa only [h₂] using burgersFiniteActionFoot_mem_minimizingFeet old origin width x₂ time
  have ho₁ := burgersFiniteAction_minimizingLabel_observation_eq old origin width label time x₁ slope
    hwidth htime hm₁ hslope
  have ho₂ := burgersFiniteAction_minimizingLabel_observation_eq old origin width label time x₂ slope
    hwidth htime hm₂ hslope
  dsimp [x₁, x₂] at ho₁ ho₂
  linarith

theorem burgersFiniteActionLabelBoundaries_eq_of_no_jump {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hzero : ∀ j : Fin (N + 1), label = burgersActionFace origin width j.val →
      burgersActionState old (j.val + 1) = burgersActionState old j.val) :
    burgersFiniteActionLabelLeft old origin width label time =
      burgersFiniteActionLabelRight old origin width label time :=
  burgersFiniteActionLabelBoundaries_eq_of_hasDerivAt old origin width label time
    (burgersFiniteActionInitialData old origin width label) hwidth htime
    (burgersInitialPrimitive_hasDerivAt_of_no_jump old origin width label hzero)

/-- A nonempty open plateau must originate at an actual nonzero initial jump,
not at an arbitrary material interface inserted into a constant region. -/
theorem burgersFiniteActionLabelPlateau_exists_initial_jump {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width label time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time)
    (hopen : burgersFiniteActionLabelLeft old origin width label time <
      burgersFiniteActionLabelRight old origin width label time) :
    ∃ j : Fin (N + 1), label = burgersActionFace origin width j.val ∧
      burgersActionState old (j.val + 1) ≠ burgersActionState old j.val := by
  by_contra hn
  have hzero (j : Fin (N + 1)) (hj : label = burgersActionFace origin width j.val) :
      burgersActionState old (j.val + 1) = burgersActionState old j.val := by
    by_contra hne
    exact hn ⟨j, hj, hne⟩
  have heq := burgersFiniteActionLabelBoundaries_eq_of_no_jump
    old origin width label time hwidth htime hzero
  rw [heq] at hopen
  exact lt_irrefl _ hopen

end NumStability

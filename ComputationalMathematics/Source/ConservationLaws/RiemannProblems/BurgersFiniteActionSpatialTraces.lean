/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionMinimizerRegularity
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionEvolution
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Actual one-sided spatial traces of the finite-action Burgers field

All true minimizing feet at a strictly earlier observation precede all those
at a later observation. Together with upper semicontinuity this identifies the
left foot limit as the least current minimizer and the right limit as the
existing greatest selected foot. The physical field therefore has both actual
one-sided traces at every positive time, with a downward jump at tied feet.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace NumStability

theorem burgersFiniteActionMinimizingFeet_ordered {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time x₁ x₂ y₁ y₂ : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) (hx : x₁ < x₂)
    (hy₁ : y₁ ∈ burgersFiniteActionMinimizingFeet old origin width x₁ time)
    (hy₂ : y₂ ∈ burgersFiniteActionMinimizingFeet old origin width x₂ time) : y₁ ≤ y₂ := by
  have h₁ := (burgersFiniteActionMinimizingFeet_iff_global_min
    old origin width x₁ time y₁ hwidth htime).mp hy₁
  have h₂ := (burgersFiniteActionMinimizingFeet_iff_global_min
    old origin width x₂ time y₂ hwidth htime).mp hy₂
  exact quadraticAction_minimizers_ordered (burgersInitialPrimitive old origin width)
    time x₁ x₂ y₁ y₂ htime hx (h₁ y₂) (h₂ y₁)

theorem burgersFiniteActionMinimizingFeet_sInf_isLeast {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    IsLeast (burgersFiniteActionMinimizingFeet old origin width x time)
      (sInf (burgersFiniteActionMinimizingFeet old origin width x time)) := by
  have hf := burgersFiniteActionMinimizingFeet_finite old origin width x time hwidth htime
  have hn : (burgersFiniteActionMinimizingFeet old origin width x time).Nonempty :=
    ⟨_, burgersFiniteActionFoot_mem_minimizingFeet old origin width x time⟩
  exact ⟨hn.csInf_mem hf, fun _ hy => csInf_le hf.bddBelow hy⟩

theorem burgersFiniteActionFoot_rightTrace {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    Tendsto (fun r => burgersFiniteActionFoot old origin width r time)
      (𝓝[>] x) (𝓝 (burgersFiniteActionFoot old origin width x time)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (burgersFiniteActionFoot_monotone
      old origin width time hwidth htime hr.le)
  · intro a ha
    have hcontain : burgersFiniteActionMinimizingFeet old origin width x time ⊆ Iio a := by
      intro y hy
      exact ((burgersFiniteActionFoot_isGreatest old origin width x time hwidth htime).2 hy).trans_lt ha
    have hnear := burgersFiniteActionMinimizingFeet_eventually_subset
      old origin width x time hwidth htime (Iio a) isOpen_Iio hcontain
    have hline : Tendsto (fun r : ℝ => (r, time)) (𝓝[>] x) (𝓝 (x, time)) :=
      (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    exact (hline.eventually hnear).mono (fun r hr =>
      hr (burgersFiniteActionFoot_mem_minimizingFeet old origin width r time))

theorem burgersFiniteActionFoot_leftTrace {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    Tendsto (fun r => burgersFiniteActionFoot old origin width r time)
      (𝓝[<] x) (𝓝 (sInf (burgersFiniteActionMinimizingFeet old origin width x time))) := by
  have hleast := burgersFiniteActionMinimizingFeet_sInf_isLeast
    old origin width x time hwidth htime
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hcontain : burgersFiniteActionMinimizingFeet old origin width x time ⊆ Ioi a := by
      intro y hy
      exact ha.trans_le (hleast.2 hy)
    have hnear := burgersFiniteActionMinimizingFeet_eventually_subset
      old origin width x time hwidth htime (Ioi a) isOpen_Ioi hcontain
    have hline : Tendsto (fun r : ℝ => (r, time)) (𝓝[<] x) (𝓝 (x, time)) :=
      (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    exact (hline.eventually hnear).mono (fun r hr =>
      hr (burgersFiniteActionFoot_mem_minimizingFeet old origin width r time))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (burgersFiniteActionMinimizingFeet_ordered old origin width time r x
      _ _ hwidth htime hr
      (burgersFiniteActionFoot_mem_minimizingFeet old origin width r time) hleast.1).trans_lt ha

theorem burgersFiniteActionEvolution_rightTrace {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    Tendsto (fun r => burgersFiniteActionEvolution old origin width r time)
      (𝓝[>] x) (𝓝 (burgersFiniteActionEvolution old origin width x time)) := by
  have hx : Tendsto (fun r : ℝ => r) (𝓝[>] x) (𝓝 x) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hf := burgersFiniteActionFoot_rightTrace old origin width x time hwidth htime
  simpa only [burgersFiniteActionEvolution_positive old origin width _ time htime,
    burgersFiniteActionVelocity] using (hx.sub hf).div_const time

theorem burgersFiniteActionEvolution_leftTrace {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    Tendsto (fun r => burgersFiniteActionEvolution old origin width r time)
      (𝓝[<] x) (𝓝 ((x - sInf
        (burgersFiniteActionMinimizingFeet old origin width x time)) / time)) := by
  have hx : Tendsto (fun r : ℝ => r) (𝓝[<] x) (𝓝 x) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hf := burgersFiniteActionFoot_leftTrace old origin width x time hwidth htime
  simpa only [burgersFiniteActionEvolution_positive old origin width _ time htime,
    burgersFiniteActionVelocity] using (hx.sub hf).div_const time

/-- The actual left trace is at least the actual right representative. -/
theorem burgersFiniteActionEvolution_leftTrace_ge_right {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 < time) :
    burgersFiniteActionEvolution old origin width x time ≤
      (x - sInf (burgersFiniteActionMinimizingFeet old origin width x time)) / time := by
  rw [burgersFiniteActionEvolution_positive old origin width x time htime,
    burgersFiniteActionVelocity]
  apply div_le_div_of_nonneg_right _ htime.le
  have hle := (burgersFiniteActionMinimizingFeet_sInf_isLeast
    old origin width x time hwidth htime).2
    (burgersFiniteActionFoot_mem_minimizingFeet old origin width x time)
  linarith

end NumStability

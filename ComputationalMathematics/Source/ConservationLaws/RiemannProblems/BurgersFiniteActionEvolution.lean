/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionInitialData
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionMeasurable
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionSpatialIntegral
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionTimeRegularity

/-!
# The same variational field with its actual initial datum

Positive times retain exactly the existing selected finite-action velocity and
potential. At time zero the field is the prescribed finite reconstruction and
the potential is its actual primitive. The nonpositive extension is convenient
for regularity; no conservation assertion at negative times is made.

Joint measurability, a genuine global field bound, initial/positive spatial
integrals and time Lipschitz regularity of the extended potential are derived.
These facts alone are not a compact-test weak or initial local-L1 trace theorem.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace NumStability

/-- The finite-action Burgers evolution, retaining the supplied profile at nonpositive times. -/
def burgersFiniteActionEvolution {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) : ℝ :=
  if time ≤ 0 then burgersFiniteActionInitialData old origin width x
  else burgersFiniteActionVelocity old origin width x time

/-- The finite-action forward potential, retaining the initial primitive at nonpositive times. -/
def burgersFiniteActionForwardPotential {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) : ℝ :=
  if time ≤ 0 then burgersInitialPrimitive old origin width x
  else burgersFiniteActionPotential old origin width x time

@[simp]
theorem burgersFiniteActionEvolution_initial {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) :
    burgersFiniteActionEvolution old origin width x 0 =
      burgersFiniteActionInitialData old origin width x := by
  simp only [burgersFiniteActionEvolution, le_refl, if_true]

theorem burgersFiniteActionEvolution_positive {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) (htime : 0 < time) :
    burgersFiniteActionEvolution old origin width x time =
      burgersFiniteActionVelocity old origin width x time :=
  ite_eq_right (not_le_of_gt htime)

@[simp]
theorem burgersFiniteActionForwardPotential_initial {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) :
    burgersFiniteActionForwardPotential old origin width x 0 =
      burgersInitialPrimitive old origin width x := by
  simp only [burgersFiniteActionForwardPotential, le_refl, if_true]

theorem burgersFiniteActionForwardPotential_positive {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) (htime : 0 < time) :
    burgersFiniteActionForwardPotential old origin width x time =
      burgersFiniteActionPotential old origin width x time :=
  ite_eq_right (not_le_of_gt htime)

theorem burgersFiniteActionEvolution_joint_measurable {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) :
    Measurable (fun z : ℝ × ℝ => burgersFiniteActionEvolution old origin width z.1 z.2) := by
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((burgersFiniteActionInitialData_measurable old origin width).comp measurable_fst)
    (burgersFiniteActionVelocity_joint_measurable old origin width)

theorem burgersFiniteActionForwardPotential_joint_measurable {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) :
    Measurable (fun z : ℝ × ℝ => burgersFiniteActionForwardPotential old origin width z.1 z.2) := by
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((burgersInitialPrimitive_continuous old origin width).measurable.comp measurable_fst)
    (burgersFiniteActionPotential_joint_measurable old origin width)

theorem burgersFiniteActionEvolution_abs_le {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x time : ℝ) (hwidth : 0 ≤ width) :
    |burgersFiniteActionEvolution old origin width x time| ≤
      burgersPrimitiveBound old := by
  unfold burgersFiniteActionEvolution
  split_ifs with ht
  · exact burgersFiniteActionInitialData_abs_le old origin width x
  · exact burgersFiniteActionVelocity_abs_le old origin width x time hwidth (lt_of_not_ge ht)

theorem burgersFiniteActionEvolution_spatial_integral {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width time left right : ℝ)
    (hwidth : 0 ≤ width) (htime : 0 ≤ time) :
    IntervalIntegrable (fun x => burgersFiniteActionEvolution old origin width x time)
      volume left right ∧
      (∫ x in left..right, burgersFiniteActionEvolution old origin width x time) =
        burgersFiniteActionForwardPotential old origin width right time -
          burgersFiniteActionForwardPotential old origin width left time := by
  by_cases ht0 : time = 0
  · subst time
    simpa only [burgersFiniteActionEvolution_initial,
      burgersFiniteActionForwardPotential_initial] using
      burgersFiniteActionInitialData_spatial_integral old origin width left right
  · have htpos : 0 < time := lt_of_le_of_ne htime (Ne.symm ht0)
    have hfun : (fun x => burgersFiniteActionEvolution old origin width x time) =
        (fun x => burgersFiniteActionVelocity old origin width x time) :=
      funext (fun x => burgersFiniteActionEvolution_positive old origin width x time htpos)
    rw [hfun, burgersFiniteActionForwardPotential_positive old origin width right time htpos,
      burgersFiniteActionForwardPotential_positive old origin width left time htpos]
    exact burgersFiniteActionVelocity_spatial_integral old origin width time left right hwidth htpos

private theorem forwardPotential_time_ordered_bound {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x s t : ℝ)
    (hwidth : 0 ≤ width) (hst : s ≤ t) :
    |burgersFiniteActionForwardPotential old origin width x s -
      burgersFiniteActionForwardPotential old origin width x t| ≤
        burgersPrimitiveBound old ^ 2 * (t - s) := by
  by_cases ht : t ≤ 0
  · simp only [burgersFiniteActionForwardPotential, ite_eq_left ht, ite_eq_left (hst.trans ht),
      sub_self, abs_zero]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hst)
  · have htpos : 0 < t := lt_of_not_ge ht
    by_cases hs : s ≤ 0
    · rw [burgersFiniteActionForwardPotential, ite_eq_left hs,
        burgersFiniteActionForwardPotential, ite_eq_right ht]
      have hb := burgersFiniteActionPotential_abs_sub_initial_le old origin width x t hwidth htpos
      rw [abs_sub_comm] at hb
      have hK := sq_nonneg (burgersPrimitiveBound old)
      have hKs := mul_nonpos_of_nonneg_of_nonpos hK hs
      nlinarith
    · rw [burgersFiniteActionForwardPotential, ite_eq_right hs,
        burgersFiniteActionForwardPotential, ite_eq_right ht]
      have hb := burgersFiniteActionPotential_time_abs_sub_le old origin width x s t
        hwidth (lt_of_not_ge hs) htpos
      rwa [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hb

theorem burgersFiniteActionForwardPotential_time_abs_sub_le {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x s t : ℝ) (hwidth : 0 ≤ width) :
    |burgersFiniteActionForwardPotential old origin width x s -
      burgersFiniteActionForwardPotential old origin width x t| ≤
        burgersPrimitiveBound old ^ 2 * |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact forwardPotential_time_ordered_bound old origin width x s t hwidth hst
  · rw [abs_sub_comm (burgersFiniteActionForwardPotential old origin width x s),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact forwardPotential_time_ordered_bound old origin width x t s hwidth hts

theorem burgersFiniteActionForwardPotential_time_lipschitz {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) (hwidth : 0 ≤ width) :
    LipschitzWith ⟨burgersPrimitiveBound old ^ 2, sq_nonneg _⟩
      (fun time => burgersFiniteActionForwardPotential old origin width x time) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa only [Real.dist_eq, NNReal.coe_mk] using!
    burgersFiniteActionForwardPotential_time_abs_sub_le old origin width x s t hwidth

end NumStability

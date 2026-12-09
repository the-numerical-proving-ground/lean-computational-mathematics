/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteActionPotentialRegularity
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersFiniteGridREA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The actual finite initial datum and its primitive

The initial datum is the supplied left state plus its consecutive jumps, with
the right value at every mesh face. It agrees pointwise with the existing finite
grid reconstruction at time zero. The same initial action primitive has this
datum as derivative away from the finite faces and hence almost everywhere.
Spatial FTC derives the actual initial masses on arbitrary finite intervals.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology Interval

namespace NumStability

/-- The finite-grid piecewise-constant initial profile for the Burgers evolution. -/
def burgersFiniteActionInitialData {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) : ℝ :=
  burgersActionState old 0 +
    ∑ j ∈ Finset.range (N + 1),
      (burgersActionState old (j + 1) - burgersActionState old j) *
        (if x < burgersActionFace origin width j then 0 else 1)

theorem burgersFiniteActionInitialData_measurable {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) :
    Measurable (burgersFiniteActionInitialData old origin width) := by
  have hterm (j : ℕ) : Measurable (fun x : ℝ =>
      (burgersActionState old (j + 1) - burgersActionState old j) *
        (if x < burgersActionFace origin width j then 0 else 1)) :=
    measurable_const.mul (Measurable.ite
      (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  exact measurable_const.add
    (Finset.measurable_fun_sum (Finset.range (N + 1)) fun j _ => hterm j)

theorem burgersFiniteActionInitialData_abs_le {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) :
    |burgersFiniteActionInitialData old origin width x| ≤
      burgersPrimitiveBound old := by
  let q := burgersActionState old
  have hterm (j : ℕ) :
      |(q (j + 1) - q j) * (if x < burgersActionFace origin width j then 0 else 1)| ≤
        |q (j + 1) - q j| := by
    split_ifs <;> simp
  unfold burgersFiniteActionInitialData burgersPrimitiveBound
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hterm j))))

/-- The right-represented scalar datum is exactly the existing finite grid
reconstruction at its initial time, including both supplied exterior states. -/
theorem burgersFiniteActionInitialData_eq_finiteGridREA {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ) :
    (fun _ : Fin 1 => burgersFiniteActionInitialData old origin width x) =
      burgersFiniteGridREA old origin width x 0 := by
  funext component
  change burgersFiniteActionInitialData old origin width x =
    burgersFiniteChain (burgersActionState old) (N + 1)
      width (x - origin) 0 component
  rw [burgersFiniteChain_initial]
  simp only [finiteRiemannChainAssembly, Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  unfold burgersFiniteActionInitialData
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hface : x - origin - (j : ℝ) * width = x - burgersActionFace origin width j := by
    rw [burgersActionFace_eq]
    ring
  rw [hface]
  by_cases hx : x < burgersActionFace origin width j
  · simp [riemannData, sub_neg, hx]
  · simp [riemannData, sub_neg, hx]

private theorem hinge_hasDerivAt_away (face x : ℝ) (hx : x ≠ face) :
    HasDerivAt (fun y => max (y - face) 0) (if x < face then 0 else 1) x := by
  by_cases hlt : x < face
  · rw [ite_eq_left hlt]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hlt] with y hy
    exact max_eq_right (sub_nonpos.mpr hy.le)
  · have hgt : face < x := lt_of_le_of_ne (le_of_not_gt hlt) hx.symm
    rw [ite_eq_right hlt]
    apply ((hasDerivAt_id x).sub_const face).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hgt] with y hy
    exact max_eq_left (sub_nonneg.mpr hy.le)

theorem burgersInitialPrimitive_hasDerivAt_initialData {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width x : ℝ)
    (hfaces : ∀ j : Fin (N + 1), x ≠ burgersActionFace origin width j.val) :
    HasDerivAt (burgersInitialPrimitive old origin width)
      (burgersFiniteActionInitialData old origin width x) x := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :=
    (hinge_hasDerivAt_away (burgersActionFace origin width j) x
      (hfaces ⟨j, Finset.mem_range.mp hj⟩)).const_mul
        (burgersActionState old (j + 1) - burgersActionState old j)
  have hsum := HasDerivAt.sum hterm
  have hbase := ((hasDerivAt_id x).sub_const origin).const_mul (burgersActionState old 0)
  change HasDerivAt (fun y : ℝ => burgersActionState old 0 * (y - origin))
    (burgersActionState old 0 * 1) x at hbase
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

theorem burgersInitialPrimitive_ae_hasDerivAt_initialData {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width : ℝ) :
    ∀ᵐ x : ℝ, HasDerivAt (burgersInitialPrimitive old origin width)
      (burgersFiniteActionInitialData old origin width x) x := by
  have hfaces : ∀ᵐ x : ℝ, ∀ j : Fin (N + 1),
      x ≠ burgersActionFace origin width j.val :=
    ae_all_iff.mpr (fun j => volume.ae_ne _)
  exact hfaces.mono (fun x hx =>
    burgersInitialPrimitive_hasDerivAt_initialData old origin width x hx)

theorem burgersFiniteActionInitialData_spatial_integral {N : ℕ}
    (old : Fin (N + 2) → ℝ) (origin width left right : ℝ) :
    IntervalIntegrable (burgersFiniteActionInitialData old origin width) volume left right ∧
      (∫ x in left..right, burgersFiniteActionInitialData old origin width x) =
        burgersInitialPrimitive old origin width right -
          burgersInitialPrimitive old origin width left := by
  have hlip : LipschitzWith ⟨burgersPrimitiveBound old,
      burgersPrimitiveBound_nonneg old⟩ (burgersInitialPrimitive old origin width) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_mk] using!
      burgersInitialPrimitive_abs_sub_le old origin width x y
  have hac := hlip.lipschitzOnWith (s := uIcc left right) |>.absolutelyContinuousOnInterval
  have heq : deriv (burgersInitialPrimitive old origin width) =ᵐ[volume]
      burgersFiniteActionInitialData old origin width := by
    filter_upwards [burgersInitialPrimitive_ae_hasDerivAt_initialData old origin width] with x hx
    exact hx.deriv
  refine ⟨hac.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae heq), ?_⟩
  calc
    _ = ∫ x in left..right, deriv (burgersInitialPrimitive old origin width) x :=
      (intervalIntegral.integral_congr_ae (heq.mono (fun _ h _ => h))).symm
    _ = _ := hac.integral_deriv_eq_sub

end NumStability

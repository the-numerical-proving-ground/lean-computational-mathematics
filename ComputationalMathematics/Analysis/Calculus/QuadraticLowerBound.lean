/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic lower bounds from second derivatives

A global lower bound on a second derivative bounds a function below by its
affine expansion plus the corresponding quadratic term. The normed-space
version applies this scalar result along a line. Both results use pointwise
second differentiability and do not require continuous second derivatives.
-/

noncomputable section
open Set
namespace NumStability

/-- A scalar second-derivative lower bound gives a global quadratic lower bound. -/
theorem quadratic_lower_bound_of_second_derivative (f f₁ f₂ : ℝ → ℝ) (κ : ℝ)
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hκ : ∀ x, κ ≤ f₂ x) (t : ℝ) :
    f 0 + f₁ 0 * t + κ / 2 * t ^ 2 ≤ f t := by
  let g : ℝ → ℝ := fun x => f x - κ / 2 * x ^ 2
  let g₁ : ℝ → ℝ := fun x => f₁ x - κ * x
  let g₂ : ℝ → ℝ := fun x => f₂ x - κ
  have hg₁ (x : ℝ) : HasDerivAt g (g₁ x) x := by
    dsimp [g, g₁]
    convert! (h₁ x).sub (((hasDerivAt_id x).pow 2).const_mul (κ / 2)) using 1
    simp only [id_eq]
    ring
  have hg₂ (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    dsimp [g₁, g₂]
    simpa only [mul_one] using! (h₂ x).sub ((hasDerivAt_id x).const_mul κ)
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg₁ x).continuousAt
  have hconv : ConvexOn ℝ univ g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f := g) (f' := g₁) (f'' := g₂)
      convex_univ hgcont.continuousOn (fun x _ => (hg₁ x).hasDerivWithinAt)
      (fun x _ => (hg₂ x).hasDerivWithinAt) ?_
    intro x _
    exact sub_nonneg.mpr (hκ x)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hs := hconv.slope_le_of_hasDerivAt (mem_univ t) (mem_univ 0) ht (hg₁ 0)
    simp only [slope_def_field, zero_sub] at hs
    have hm := (div_le_iff₀ (neg_pos.mpr ht)).mp hs
    dsimp [g, g₁] at hm
    nlinarith
  · simp
  · have hs := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ t) ht (hg₁ 0)
    simp only [slope_def_field, sub_zero] at hs
    have hm := (le_div_iff₀ ht).mp hs
    dsimp [g, g₁] at hm
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A diagonal second Fréchet derivative bound gives a quadratic bound along every line. -/
theorem quadratic_lower_bound_of_second_fderiv (U : E → ℝ) (κ : ℝ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (x v : E) :
    U x + fderiv ℝ U x v + κ / 2 * ‖v‖ ^ 2 ≤ U (x + v) := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [zero_add, one_smul] using!
      (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
  have hfirst (t : ℝ) : HasDerivAt (fun s : ℝ => U (x + s • v))
      (fderiv ℝ U (x + t • v) v) t :=
    (hU (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hsecond (t : ℝ) : HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • v) v)
      (fderiv ℝ (fderiv ℝ U) (x + t • v) v v) t := by
    have hd := (hDU (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa using hd.clm_apply (hasDerivAt_const t v)
  have h := quadratic_lower_bound_of_second_derivative (fun t : ℝ => U (x + t • v))
    (fun t : ℝ => fderiv ℝ U (x + t • v) v)
    (fun t : ℝ => fderiv ℝ (fderiv ℝ U) (x + t • v) v v)
    (κ * ‖v‖ ^ 2) hfirst hsecond (fun t => hκ (x + t • v) v) 1
  simp only [zero_smul, add_zero, one_smul, one_pow, mul_one] at h
  convert h using 1
  ring

end NumStability

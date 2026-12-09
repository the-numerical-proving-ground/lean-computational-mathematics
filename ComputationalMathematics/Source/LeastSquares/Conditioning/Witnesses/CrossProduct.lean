import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.NormalEquations
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.FloatingPoint.Model

namespace NumStability

/-!
# An addition perturbation within a relative-error budget

A rounding model for the sensitivity analysis related to.
 also uses this model for its QR comparisons.
-/

/-- The source inequality `0 < epsilon < sqrt u` implies `epsilon^2 < u`. -/
theorem CrossProductExample_epsilon_sq_lt_u
    {epsilon u : ℝ} (hepsilon : 0 < epsilon)
    (hepsilon_u : epsilon < Real.sqrt u) :
    epsilon ^ 2 < u := by
  have hsqrt_pos : 0 < Real.sqrt u := lt_trans hepsilon hepsilon_u
  have hu_pos : 0 < u := Real.sqrt_pos.mp hsqrt_pos
  have hsq : epsilon * epsilon < Real.sqrt u * Real.sqrt u :=
    mul_self_lt_mul_self hepsilon.le hepsilon_u
  rw [show Real.sqrt u * Real.sqrt u = u by
    nlinarith [Real.sq_sqrt hu_pos.le]] at hsq
  simpa [pow_two] using hsq
/-- A relative-error model with one inexact addition.

For arbitrary `epsilon` and `u` satisfying `epsilon^2 < u`, the only
potentially inexact primitive operation is the sensitive addition
`1 + epsilon^2`, which is rounded back to `1`.  Its relative-error witness is
`-epsilon^2 / (1 + epsilon^2)`; the model budget is proved from
`epsilon^2 < u`.  All other additions and every subtraction, multiplication,
division, and square root are exact.

This is an executable `FPModel`, not a separately postulated rounded Gram
matrix. -/
noncomputable def CrossProductExampleFP
    (epsilon u : ℝ) (hepsilon_sq : epsilon ^ 2 < u) : FPModel where
  u := u
  u_nonneg := (sq_nonneg epsilon).trans hepsilon_sq.le
  fl_add := fun x y =>
    if x = 1 ∧ y = epsilon ^ 2 then 1 else x + y
  fl_sub := fun x y => x - y
  fl_mul := fun x y => x * y
  fl_div := fun x y => x / y
  fl_sqrt := fun x => Real.sqrt x
  fl_add_zero := by
    intro x
    simp
  model_add := by
    intro x y
    have hu : 0 ≤ u := (sq_nonneg epsilon).trans hepsilon_sq.le
    have hden_pos : 0 < 1 + epsilon ^ 2 := by
      nlinarith [sq_nonneg epsilon]
    by_cases h : x = 1 ∧ y = epsilon ^ 2
    · refine ⟨-(epsilon ^ 2) / (1 + epsilon ^ 2), ?_, ?_⟩
      · calc
          |-(epsilon ^ 2) / (1 + epsilon ^ 2)| =
              epsilon ^ 2 / (1 + epsilon ^ 2) := by
                rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg epsilon),
                  abs_of_pos hden_pos]
          _ ≤ epsilon ^ 2 := by
                apply div_le_self (sq_nonneg epsilon)
                nlinarith [sq_nonneg epsilon]
          _ ≤ u := hepsilon_sq.le
      change (if x = 1 ∧ y = epsilon ^ 2 then 1 else x + y) =
        (x + y) * (1 + (-(epsilon ^ 2) / (1 + epsilon ^ 2)))
      rw [ite_eq_left h, h.1, h.2]
      field_simp [ne_of_gt hden_pos]
      ring
    · refine ⟨0, by simpa using hu, ?_⟩
      change (if x = 1 ∧ y = epsilon ^ 2 then 1 else x + y) =
        (x + y) * (1 + 0)
      rw [ite_eq_right h]
      ring
  model_sub := by
    intro x y
    refine ⟨0, by simpa using (sq_nonneg epsilon).trans hepsilon_sq.le, by ring⟩
  model_mul := by
    intro x y
    refine ⟨0, by simpa using (sq_nonneg epsilon).trans hepsilon_sq.le, by ring⟩
  model_div := by
    intro x y _hy
    refine ⟨0, by simpa using (sq_nonneg epsilon).trans hepsilon_sq.le, by ring⟩
  model_sqrt := by
    intro x _hx
    refine ⟨0, by simpa using (sq_nonneg epsilon).trans hepsilon_sq.le, by ring⟩
/-- The symbolic model carries exactly the requested unit roundoff. -/
theorem CrossProductExampleFP_u
    (epsilon u : ℝ) (hepsilon_sq : epsilon ^ 2 < u) :
    (CrossProductExampleFP epsilon u hepsilon_sq).u = u := rfl

end NumStability

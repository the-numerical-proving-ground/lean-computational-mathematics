import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Analysis.ConditionEstimatorLowerBound
import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# ConditionNumbers ConditionEstimators

Canonical destination for material split out of
`NumStability.Algorithms.One-norm condition estimation` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace OneNormEstimationAnalysis

open scoped BigOperators

/-- **1-norm condition number** (region, ):
      `κ₁(A) = ‖A‖₁·‖A⁻¹‖₁`.

    Re-export of `condOneNumber` .  The inverse is
    supplied explicitly as `B` (the matrix the estimator actually samples,
    accessed through linear solves); `kappaOne_eq_of_rightInverse` pins `B`
    to Mathlib's canonical inverse when `A * B = 1`. -/
noncomputable def kappaOne {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  condOneNumber A B

/-- `κ₁(A) ≥ 0`. -/
theorem kappaOne_nonneg {n : ℕ} (A B : Fin n → Fin n → ℝ) :
    0 ≤ kappaOne A B :=
  condOneNumber_nonneg A B

/-- **κ₁ at the genuine inverse**.

    When `B` is an actual right inverse of `A` (`A * B = 1`), `kappaOne A B`
    is the `‖A‖₁·‖A⁻¹‖₁` with Mathlib's canonical inverse. Re-export
    of `condOneNumber_eq_kappaOne_of_rightInverse`. -/
theorem kappaOne_eq_of_rightInverse {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (h : (Matrix.of A : Matrix (Fin n) (Fin n) ℝ) *
         (Matrix.of B : Matrix (Fin n) (Fin n) ℝ) = 1) :
    kappaOne A B =
      oneNorm A *
        oneNorm (fun i j => (Matrix.of A : Matrix (Fin n) (Fin n) ℝ)⁻¹ i j) :=
  condOneNumber_eq_kappaOne_of_rightInverse A B h

end OneNormEstimationAnalysis
end NumStability

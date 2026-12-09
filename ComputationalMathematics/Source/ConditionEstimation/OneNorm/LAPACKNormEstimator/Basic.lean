import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.NormEstimation.OneNorm.LAPACK.Basic
import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# LAPACKNormEstimator Basic

Canonical destination for material split out of
`NumStability.Algorithms.One-norm condition estimation` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace OneNormEstimationAnalysis

open scoped BigOperators

/-- The scalar estimate γ returned by the LAPACK norm estimator (
    obtained from the repository's
    `lapackNormEstimator`. -/
noncomputable def lapackNormEstimateGamma {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  lapackNormEstimator hn A

end OneNormEstimationAnalysis
end NumStability

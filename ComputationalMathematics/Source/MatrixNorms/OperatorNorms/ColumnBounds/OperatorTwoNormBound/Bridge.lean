import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixNorms.OperatorNorms.ColumnBounds.Core.Results
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds

/-!
# OperatorTwoNormBound Bridge

Canonical destination for material split out of
`NumStability.Algorithms.Ch14Lemma66Op2Bridge` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

namespace AbsoluteFactorOperatorNormBridge

/-- Square matrices have `rank ≤ n` (Mathlib `Matrix.rank_le_width`), recast for
the local `complexMatrixRank`. -/
theorem absoluteFactor_rank_le_card {n : ℕ} (B : CMatrix n n) :
    complexMatrixRank B ≤ n := by
  rw [complexMatrixRank]
  exact Matrix.rank_le_width _

/-- **Bridge / key inequality (used in Ch.10 and
Ch.14 ).** For a square matrix `B`,

    ‖ |B| ‖₂ ≤ √n · ‖B‖₂,

where `|B| = complexAbsMatrix B` is the entrywise absolute value.  The proof
*applies* `MatrixColumnNormComparisons.columnNorm_c_op2_le` to `A := |B|` (using `‖ |B|ᵢⱼ ‖ = ‖Bᵢⱼ‖`)
and then bounds `√(rank B) ≤ √n` via `absoluteFactor_rank_le_card`. -/
theorem absMatrix_operatorNorm_le_sqrt_card {n : ℕ} (hn : 0 < n) (B : CMatrix n n) :
    complexMatrixOp2 (complexAbsMatrix B) ≤ Real.sqrt (n : ℝ) * complexMatrixOp2 B := by
  have hentry : ∀ i j, ‖complexAbsMatrix B i j‖ ≤ ‖B i j‖ := fun i j =>
    le_of_eq (complexAbsMatrix_norm_apply B i j)
  refine (MatrixColumnNormComparisons.columnNorm_c_op2_le hn (complexAbsMatrix B) B hentry).trans ?_
  have hrank : (complexMatrixRank B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast absoluteFactor_rank_le_card B
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (complexMatrixOp2_nonneg B)

end AbsoluteFactorOperatorNormBridge
end NumStability

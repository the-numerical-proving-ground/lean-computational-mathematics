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
import ComputationalMathematics.Source.MatrixNorms.OperatorNorms.ColumnBounds.OperatorTwoNormBound.Bridge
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
# AbsoluteFactorNorm Bridge

Canonical destination for material split out of
`NumStability.Algorithms.Ch14Lemma66Op2Bridge` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

namespace AbsoluteFactorOperatorNormBridge

/-- Ch.10, key inequality.** ch10.txt: "The key inequality
is `‖ |R| ‖₂² ≤ n‖R‖₂²`". Squaring the bridge inequality for
the (square) computed Cholesky factor `R`. -/
theorem absFactor_operatorNormSq_le {n : ℕ} (hn : 0 < n) (R : CMatrix n n) :
    complexMatrixOp2 (complexAbsMatrix R) ^ 2 ≤ (n : ℝ) * complexMatrixOp2 R ^ 2 := by
  have hbase := absMatrix_operatorNorm_le_sqrt_card hn R
  have h0 : 0 ≤ complexMatrixOp2 (complexAbsMatrix R) := complexMatrixOp2_nonneg _
  calc complexMatrixOp2 (complexAbsMatrix R) ^ 2
      ≤ (Real.sqrt (n : ℝ) * complexMatrixOp2 R) ^ 2 := pow_le_pow_left₀ h0 hbase 2
    _ = Real.sqrt (n : ℝ) ^ 2 * complexMatrixOp2 R ^ 2 := by ring
    _ = (n : ℝ) * complexMatrixOp2 R ^ 2 := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]

end AbsoluteFactorOperatorNormBridge
end NumStability

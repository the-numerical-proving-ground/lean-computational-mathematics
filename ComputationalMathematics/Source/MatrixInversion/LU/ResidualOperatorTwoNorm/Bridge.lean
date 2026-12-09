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
# ResidualOperatorTwoNorm Bridge

Canonical destination for material split out of
`NumStability.Algorithms.Ch14Lemma66Op2Bridge` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

namespace AbsoluteFactorOperatorNormBridge

/-- Ch.14, residual-lift step.** A residual matrix `E`
componentwise dominated by a square matrix `B` (`|E| ≤ |B|` entrywise) obeys the
2-norm bound `‖E‖₂ ≤ √n · ‖B‖₂` — the `‖G‖₂ ≤ …√n…` move that yields
`‖X̂A − I‖₂ ≤ dₙ u ‖A‖₂ ‖X̂‖₂`.  This applies `MatrixColumnNormComparisons.columnNorm_c_op2_le` directly
to `E` and `B`. -/
theorem matrixInverseResidual_op2_le_sqrt_card {n : ℕ} (hn : 0 < n)
    (E B : CMatrix n n) (h : ∀ i j, ‖E i j‖ ≤ ‖B i j‖) :
    complexMatrixOp2 E ≤ Real.sqrt (n : ℝ) * complexMatrixOp2 B := by
  refine (MatrixColumnNormComparisons.columnNorm_c_op2_le hn E B h).trans ?_
  have hrank : (complexMatrixRank B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast absoluteFactor_rank_le_card B
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (complexMatrixOp2_nonneg B)

end AbsoluteFactorOperatorNormBridge
end NumStability

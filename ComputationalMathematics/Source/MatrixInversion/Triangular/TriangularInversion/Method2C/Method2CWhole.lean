import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.DotProduct
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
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
import ComputationalMathematics.Source.MatrixInversion.Triangular.TriangularInversion.Method1B.BlockTriInverse
import ComputationalMathematics.Source.MatrixInversion.Triangular.TriangularInversion.Method2.Method2Loop
import ComputationalMathematics.Source.MatrixInversion.Triangular.TriangularInversion.Method2C.Method2C

/-!
# TriangularInversion Method2C Method2CWhole

Canonical destination for material split out of
`NumStability.Algorithms.Ch14Method2CWhole` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

namespace MatrixInverseAnalysis

/-- **Method 2C block triangular inverse, general N-block
    form.**

    `method2CInv fp bs L` is the matrix `X` computed by Method 2C on the
    lower triangular `L : Fin bs.sum → Fin bs.sum → ℝ`, where `bs : List ℕ` is
    the list of block sizes (so `n = bs.sum` and the number of blocks is
    `bs.length`). The recursion is the outer block loop:

    * `[]` (empty partition, `Fin 0`): the (vacuous) empty matrix.
    * `b :: rest`: peel the leading `b × b` block `L₁₁`; invert it by the
      concrete Method 2 loop `method2Inv`; recurse Method 2C
      on the trailing `(bs.sum − b) × (bs.sum − b)` submatrix `matrixInverseBlk22`;
      form the off-diagonal `(2,1)` block by the wave-2 matmul +
      back-substitution step inside `method2CBlockInverse`.

    Because `(b :: rest).sum` is definitionally `b + rest.sum`, the assembled
    `Fin (b + rest.sum)` matrix has exactly the ambient index type, so the
    recursion needs no index casts. -/
noncomputable def method2CInv (fp : FPModel) :
    (bs : List ℕ) → (L : Fin bs.sum → Fin bs.sum → ℝ) → Fin bs.sum → Fin bs.sum → ℝ
  | [], L => L
  | (b :: rest), L =>
      method2CBlockInverse fp b rest.sum L
        (method2Inv b fp (matrixInverseBlk11 b rest.sum L))
        (method2CInv fp rest (matrixInverseBlk22 b rest.sum L))

/-- Defining equation of the block Method 2C inverse at a nonempty partition:
    leading block by Method 2, trailing block by the Method 2C recursion, and
    the off-diagonal assembled by `method2CBlockInverse`. -/
lemma method2CInv_cons (fp : FPModel) (b : ℕ) (rest : List ℕ)
    (L : Fin (b + rest.sum) → Fin (b + rest.sum) → ℝ) :
    method2CInv fp (b :: rest) L
      = method2CBlockInverse fp b rest.sum L
          (method2Inv b fp (matrixInverseBlk11 b rest.sum L))
          (method2CInv fp rest (matrixInverseBlk22 b rest.sum L)) := rfl

/-- The leading `(1,1)` block of a matrix with nonzero diagonal has nonzero
    diagonal. -/
lemma m2c_blk11_diag (b m : ℕ) (L : Fin (b + m) → Fin (b + m) → ℝ)
    (hdiag : ∀ i : Fin (b + m), L i i ≠ 0) :
    ∀ a : Fin b, matrixInverseBlk11 b m L a a ≠ 0 := fun _ => hdiag _

/-- The leading `(1,1)` block of a lower triangular matrix is lower triangular. -/
lemma m2c_blk11_lt (b m : ℕ) (L : Fin (b + m) → Fin (b + m) → ℝ)
    (hLT : ∀ i j : Fin (b + m), j.val > i.val → L i j = 0) :
    ∀ i j : Fin b, j.val > i.val → matrixInverseBlk11 b m L i j = 0 := by
  intro i j h; apply hLT; simpa [matrixInverseBlk11, Fin.val_castAdd] using h

/-- The trailing `(2,2)` block of a matrix with nonzero diagonal has nonzero
    diagonal. -/
lemma m2c_blk22_diag (b m : ℕ) (L : Fin (b + m) → Fin (b + m) → ℝ)
    (hdiag : ∀ i : Fin (b + m), L i i ≠ 0) :
    ∀ a : Fin m, matrixInverseBlk22 b m L a a ≠ 0 := fun _ => hdiag _

/-- The trailing `(2,2)` block of a lower triangular matrix is lower
    triangular. -/
lemma m2c_blk22_lt (b m : ℕ) (L : Fin (b + m) → Fin (b + m) → ℝ)
    (hLT : ∀ i j : Fin (b + m), j.val > i.val → L i j = 0) :
    ∀ i j : Fin m, j.val > i.val → matrixInverseBlk22 b m L i j = 0 := by
  intro i j h; apply hLT; simp only [Fin.val_natAdd]; omega

/-- The explicit whole-matrix constant `cₙ = γ_{n+2} + 2γ_n + γ_n²`
-/
noncomputable def m2c_const (fp : FPModel) (n : ℕ) : ℝ :=
  gamma fp (n + 2) + gamma fp n + gamma fp n + gamma fp n * gamma fp n

lemma m2c_const_nonneg (fp : FPModel) (n : ℕ) (hval : gammaValid fp (n + 2)) :
    0 ≤ m2c_const fp n := by
  have hn : gammaValid fp n := gammaValid_mono fp (by omega) hval
  have h1 : 0 ≤ gamma fp (n + 2) := gamma_nonneg fp hval
  have h2 : 0 ≤ gamma fp n := gamma_nonneg fp hn
  have := mul_nonneg h2 h2
  unfold m2c_const
  linarith

end MatrixInverseAnalysis
end NumStability

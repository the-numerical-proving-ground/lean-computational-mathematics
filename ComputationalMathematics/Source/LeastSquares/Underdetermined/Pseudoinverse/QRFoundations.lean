import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Solve.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidt
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Specifications.UnderdeterminedSpec
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.TransposeQR.QRFoundations
import ComputationalMathematics.Source.LeastSquares.Underdetermined.SolutionSet.QRFoundations
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec

/-!
# QR Foundations

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/



namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-!
# QR foundations for

This file packages the exact algebra on. An exact QR
certificate for `A^T` has the repository shape

`finiteTranspose A = matMulRectLeft Q (lsQRTallBlock R)`.

The rounded Householder factor has a different domain: source full row rank is
paired with the explicit computed-top-block nonbreakdown condition already
recorded by `QMethodFullRowRankComputedQRDomain`.
-/










































































































































































































































































































/-- the Q-method vector and the canonical Gram
    pseudoinverse action are the same vector under one exact QR/full-rank
    domain. -/
theorem q_method_eq_gram_pseudoinverse_of_full_row_rank_exact_qr
    {m k : ℕ}
    (A : Fin m → Fin (m + k) → ℝ)
    (Q : Fin (m + k) → Fin (m + k) → ℝ)
    (R : Fin m → Fin m → ℝ)
    (b y1 : Fin m → ℝ)
    (hQ : IsOrthogonal (m + k) Q)
    (hAT : finiteTranspose A =
      matMulRectLeft Q (lsQRTallBlock (k := k) R))
    (hfull : lsRealRectColRank (finiteTranspose A) = m)
    (hy1 : (fun j : Fin m => ∑ i : Fin m, R i j * y1 i) = b) :
    matMulVec (m + k) Q (Fin.append y1 (0 : Fin k → ℝ)) =
      rectMatMulVec (undetAplusOfGramNonsingInv A) b := by
  have hdetGram :
      Matrix.det (rectGram A : Matrix (Fin m) (Fin m) ℝ) ≠ 0 :=
    rectGram_det_ne_zero_of_transpose_full_col_rank A hfull
  have hcanonical :
      RectMinNormSolution m (m + k) A b
        (rectMatMulVec (undetAplusOfGramNonsingInv A) b) :=
    rect_pseudoinverse_formula_min_norm_of_gram_det_ne_zero
      A b hdetGram
  have hunique :=
    (unique_min_norm_of_full_row_rank_exact_qr
      A Q R b y1 hQ hAT hfull hy1
        (rectMatMulVec (undetAplusOfGramNonsingInv A) b)).mp hcanonical
  exact hunique.symm















































































/--  in the `R^{-T}b` form. -/
theorem inverse_coordinates_eq_gram_pseudoinverse_of_full_row_rank_exact_qr
    {m k : ℕ}
    (A : Fin m → Fin (m + k) → ℝ)
    (Q : Fin (m + k) → Fin (m + k) → ℝ)
    (R : Fin m → Fin m → ℝ)
    (b : Fin m → ℝ)
    (hQ : IsOrthogonal (m + k) Q)
    (hAT : finiteTranspose A =
      matMulRectLeft Q (lsQRTallBlock (k := k) R))
    (hfull : lsRealRectColRank (finiteTranspose A) = m) :
    matMulVec (m + k) Q
        (Fin.append
          (matMulVec m (nonsingInv m (matTranspose R)) b)
          (0 : Fin k → ℝ)) =
      rectMatMulVec (undetAplusOfGramNonsingInv A) b := by
  have hdetR :=
    top_R_det_ne_zero_of_full_row_rank_exact_qr
      A Q R hQ hAT hfull
  have hdetT :
      Matrix.det (matTranspose R : Matrix (Fin m) (Fin m) ℝ) ≠ 0 := by
    change
      Matrix.det (Matrix.transpose (R : Matrix (Fin m) (Fin m) ℝ)) ≠ 0
    simpa [Matrix.det_transpose] using hdetR
  have hInv :=
    isInverse_nonsingInv_of_det_ne_zero m (matTranspose R) hdetT
  have hy1 :
      (fun j : Fin m =>
        ∑ i : Fin m,
          R i j * matMulVec m (nonsingInv m (matTranspose R)) b i) = b := by
    simpa [matMulVec, matTranspose] using!
      matMulVec_of_isRightInverse
        (matTranspose R) (nonsingInv m (matTranspose R)) hInv.2 b
  exact
    q_method_eq_gram_pseudoinverse_of_full_row_rank_exact_qr
      A Q R b (matMulVec m (nonsingInv m (matTranspose R)) b)
        hQ hAT hfull hy1

end NumStability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.Cholesky.CholeskyDemmel
import ComputationalMathematics.Algorithms.Cholesky.CholeskyFl
import ComputationalMathematics.Algorithms.Cholesky.CholeskyNonsym
import ComputationalMathematics.Algorithms.Cholesky.CholeskySpec
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.ErrorAnalysis.Certificates
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Perturbation.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.ScaledStage
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralExtrema.Basic
import ComputationalMathematics.Analysis.MatrixSpectral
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
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.AbsoluteFactorBounds.AbsoluteFactorNorm.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.Mathias.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Complex.ComplexPositiveDefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PivotSequenceStability.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.CompletePivotingBound
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.UnpivotedGrowth.Basic
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.LeadingMinorsCounterexample.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Exact.Factorization.Basic
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ErrorAnalysis.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Existence
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.SchurComplement
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Termination
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.WNormBound
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.RoundedCholesky.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.Success.FailureVacuity.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ComponentwisePerturbation.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.NormwiseDiscrepancy.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.PsdErrorAnalysis

/-!
# Unbounded leading-block solves

Positive semidefiniteness alone gives no uniform bound when solving against a
leading block. The construction checks nonnegativity by completing a square.
-/

open scoped BigOperators

namespace NumStability

/-- For each pair of equal-sized blocks, a positive semidefinite matrix can
have an identity leading block and an arbitrarily large cross-block action. -/
theorem posSemiDef_leadingBlockSolve_unbounded (n : ℕ) (C : ℝ) :
    ∃ A : Fin (n + n) → Fin (n + n) → ℝ, ∃ scale : ℝ,
      C < scale ∧ IsPosSemiDef (n + n) A ∧
      (∀ v : Fin n → ℝ, ∀ i : Fin n,
        (∑ j : Fin n, A (Fin.castAdd n i) (Fin.castAdd n j) * v j) = v i) ∧
      (∀ v : Fin n → ℝ, ∀ i : Fin n,
        (∑ j : Fin n, A (Fin.castAdd n i) (Fin.natAdd n j) * v j) = scale * v i) := by
  let scale : ℝ := |C| + 1
  let diag (d : ℝ) (i j : Fin n) : ℝ := if i = j then d else 0
  let A : Fin (n + n) → Fin (n + n) → ℝ :=
    Fin.addCases (fun i => Fin.addCases (diag 1 i) (diag scale i))
      (fun i => Fin.addCases (diag scale i) (diag (scale ^ 2 + 1) i))
  refine ⟨A, scale, (le_abs_self C).trans_lt (lt_add_one _), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    refine Fin.addCases (m := n) (n := n) (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (m := n) (n := n) (fun j => ?_) (fun j => ?_) j <;>
      simp only [A, diag, Fin.addCases_left, Fin.addCases_right, eq_comm]
  · intro x
    simp only [Fin.sum_univ_add (a := n) (b := n), A, Fin.addCases_left, Fin.addCases_right, diag,
      mul_ite, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    nlinarith [sq_nonneg (x (Fin.castAdd n i) + scale * x (Fin.natAdd n i)),
      sq_nonneg (x (Fin.natAdd n i))]
  · intro v i
    simp only [A, diag, Fin.addCases_left, ite_mul, zero_mul, Fintype.sum_ite_eq, one_mul]
  · intro v i
    simp only [A, diag, Fin.addCases_left, Fin.addCases_right, ite_mul, zero_mul,
      Fintype.sum_ite_eq]

end NumStability

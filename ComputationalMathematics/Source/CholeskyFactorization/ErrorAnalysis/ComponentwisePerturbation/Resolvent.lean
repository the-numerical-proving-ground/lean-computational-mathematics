import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.InverseBounds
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

/-!
# ComponentwisePerturbation Resolvent

Canonical destination for material split out of
`NumStability.Algorithms.CholeskyComponentwise` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

noncomputable section

namespace NumStability

/-- The normalized perturbation matrix in the theorem:
`Gtilde = Rhat⁻ᵀ DeltaA Rhat⁻¹`. -/
noncomputable def gtilde {n : ℕ}
    (RhatInv DeltaA : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  rectMatMul (finiteTranspose RhatInv) (rectMatMul DeltaA RhatInv)

/-- The matrix appearing before `|Rhat|` in the printed componentwise bound. -/
noncomputable def componentwiseEnvelope {n : ℕ}
    (Gtilde : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  luFactorTriuPart
    (rectMatMul (absMatrix n Gtilde)
      (nonsingInv n (matSub_id n (absMatrix n Gtilde))))

/-- Congruence by an arbitrary real matrix preserves symmetry. -/
theorem Gtilde_symmetric {n : ℕ}
    (RhatInv DeltaA : Fin n → Fin n → ℝ)
    (hDeltaSym : IsSymmetricFiniteMatrix DeltaA) :
    IsSymmetricFiniteMatrix (gtilde RhatInv DeltaA) := by
  intro i j
  unfold gtilde rectMatMul finiteTranspose
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hDeltaSym l k]
  ring

end NumStability

end

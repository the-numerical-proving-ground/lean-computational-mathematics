import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinMixedTail.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinMixedTailEntrywiseExpectation.Contract

/-!
# Proof of the mixed-tail matrix Bernstein inequality

The entrywise square `Square A` equals the matrix power `A ^ 2`, so the statement coincides
with the formulation written with matrix powers, which is already proved.
-/

noncomputable section
universe u
open scoped BigOperators
namespace NumStability.HDP.Contract.MatrixBernsteinMixedTail

/-- The entrywise square of a matrix equals its square in the matrix ring. -/
theorem square_eq_pow {n : ℕ}
    (A : NumStability.HDP.Matrix.RealSpectral.RealMatrix n) : Square A = A ^ 2 := by
  ext r s
  simp only [Square, pow_two, Matrix.mul_apply]

theorem statement_equivalence : Statement.{u} ↔
    MatrixBernsteinMixedTailEntrywiseExpectation.Statement.{u} := by
  unfold Statement MatrixBernsteinMixedTailEntrywiseExpectation.Statement
  simp_rw [square_eq_pow]
  rfl

theorem contract : Statement.{u} :=
  statement_equivalence.mpr MatrixBernsteinMixedTailEntrywiseExpectation.contract

end NumStability.HDP.Contract.MatrixBernsteinMixedTail

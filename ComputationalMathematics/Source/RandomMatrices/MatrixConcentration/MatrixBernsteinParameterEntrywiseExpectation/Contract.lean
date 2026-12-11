import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterEntrywiseExpectation.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterCoordinateNorm.Contract

/-!
# Proof of the matrix Bernstein parameter optimization with entrywise expectations

The statement follows from the formulation with Bochner integrals through the equivalence of
the two kinds of expectation.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixBernsteinParameterEntrywiseExpectation

theorem contract : Statement.{u} :=
  statement_equivalence.mpr MatrixBernsteinParameterCoordinateNorm.contract

end NumStability.HDP.Contract.MatrixBernsteinParameterEntrywiseExpectation

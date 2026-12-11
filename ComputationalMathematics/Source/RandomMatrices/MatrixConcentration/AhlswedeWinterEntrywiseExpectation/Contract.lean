import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterEntrywiseExpectation.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterCoordinateOperatorNorm.Contract

/-!
# Proof of the Ahlswede–Winter bound with entrywise expectations

The bound follows from the formulation with Bochner integrals through the equivalence of the
two kinds of expectation.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.AhlswedeWinterEntrywiseExpectation

theorem contract : Statement.{u} :=
  statement_equivalence.mpr AhlswedeWinterCoordinateOperatorNorm.contract

end NumStability.HDP.Contract.AhlswedeWinterEntrywiseExpectation

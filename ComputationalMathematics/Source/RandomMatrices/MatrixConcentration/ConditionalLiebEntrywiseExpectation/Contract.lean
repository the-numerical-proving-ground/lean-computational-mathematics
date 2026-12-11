import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.ConditionalLiebEntrywiseExpectation.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.ConditionalLiebBochnerExpectation.Contract

/-!
# Proof of the conditional Lieb iteration with entrywise expectations

The statement follows from the formulation with Bochner integrals through the equivalence of
the two kinds of expectation.
-/

noncomputable section
universe u
namespace NumStability.HDP.Contract.ConditionalLiebEntrywiseExpectation

/-- The conditional and integrated trace inequalities of the Lieb iteration, with entrywise
expectations. -/
theorem contract : Statement.{u} :=
  statement_equivalence.mpr ConditionalLiebBochnerExpectation.contract

end NumStability.HDP.Contract.ConditionalLiebEntrywiseExpectation

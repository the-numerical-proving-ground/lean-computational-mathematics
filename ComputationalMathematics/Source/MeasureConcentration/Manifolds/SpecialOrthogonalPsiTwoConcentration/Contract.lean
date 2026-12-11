import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalPsiTwoConcentration.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalHaarLawConcentration.Contract

/-!
# `ψ₂` concentration on `SO(n)`: proof

The proposition is definitionally equal to `SpecialOrthogonalHaarLawConcentration.Statement`,
whose proof applies.
-/

universe u

namespace NumStability.HDP.Contract.SpecialOrthogonalPsiTwoConcentration

theorem statement_equivalence :
    Statement.{u} ↔ SpecialOrthogonalHaarLawConcentration.Statement.{u} := Iff.rfl

theorem contract : Statement.{u} :=
  SpecialOrthogonalHaarLawConcentration.contract

end NumStability.HDP.Contract.SpecialOrthogonalPsiTwoConcentration

import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianAllUnitCorrections
import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianOverlapObstructionChildren

/-! Whole-parent discrepancy counterpart.
The ordered conjunction retains the formal counterexample and every separately
named analyst correction. It does not assert the false printed claim. -/

namespace NumStability.HDP.Contract.DiscrepancyParents

def gaussianMixtureOverlapWholeParent : Prop :=
    NumStability.HDP.Contract.DiscrepancyChildren.GaussianOverlapObstructionWitnessTarget ∧
    NumStability.HDP.Contract.DiscrepancyChildren.GaussianAllUnit.AllUnitCorrectionChildTarget

end NumStability.HDP.Contract.DiscrepancyParents

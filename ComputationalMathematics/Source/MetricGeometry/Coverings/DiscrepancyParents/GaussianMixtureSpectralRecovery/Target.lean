import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianAllUnitCorrections
import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianSpectralRecoveryChildren

/-! Whole-parent discrepancy counterpart.
The ordered conjunction retains the formal counterexample and every separately
named analyst correction. It does not assert the false printed claim. -/

namespace NumStability.HDP.Contract.DiscrepancyParents

def gaussianSpectralRecoveryWholeParent : Prop :=
    NumStability.HDP.Contract.DiscrepancyChildren.GaussianMixtureSpectralRecoveryWitnessTarget ∧
    NumStability.HDP.Contract.DiscrepancyChildren.GaussianAllUnit.AllUnitGaussianRecoveryCorrectionTarget

end NumStability.HDP.Contract.DiscrepancyParents

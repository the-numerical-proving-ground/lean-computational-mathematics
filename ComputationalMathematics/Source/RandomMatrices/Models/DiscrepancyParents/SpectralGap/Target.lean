import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.DiscrepancyChildren.LooplessBlockSpectrumContracts
import ComputationalMathematics.Source.RandomVectors.NormConcentration.DiscrepancyChildren.SignalNormChildren
import ComputationalMathematics.Source.RandomMatrices.Models.DiscrepancyChildren.SpectralGapChildren

/-! Whole-parent discrepancy counterpart.
The ordered conjunction retains the formal counterexample and every separately
named analyst correction. It does not assert the false printed claim. -/

namespace NumStability.HDP.Contract.DiscrepancyParents

def spectralGapWholeParent : Prop :=
    NumStability.HDP.Contract.DiscrepancyChildren.SBMSpectralGapWitnessChildTarget ∧
    NumStability.HDP.Contract.DiscrepancyChildren.CorrectionChildTarget ∧
    NumStability.HDP.Contract.DiscrepancyChildren.SBMSignalNormCorrectionChildTarget ∧
    NumStability.HDP.Contract.DiscrepancyChildren.SBMSpectralGapCorrectionChildTarget

end NumStability.HDP.Contract.DiscrepancyParents

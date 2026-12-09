import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.DiscrepancyChildren.LooplessBlockSpectrumCorrection
import ComputationalMathematics.Source.RandomVectors.NormConcentration.DiscrepancyChildren.SignalNormCorrectionProof
import ComputationalMathematics.Source.RandomMatrices.Models.DiscrepancyChildren.SpectralGapCorrectionProof
import ComputationalMathematics.Source.RandomMatrices.Models.DiscrepancyChildren.SpectralGapWitnessProof
import ComputationalMathematics.Source.RandomMatrices.Models.DiscrepancyParents.SpectralGap.Target

/-!
# Spectral gap: witness and complete corrected counterpart

Assemble the separately named child results in the target's declared order.
-/

namespace NumStability.HDP.Contract.DiscrepancyParents

/-- The indexed-gap counterexample and the complete corrected spectral statements. -/
theorem spectralGapWholeParent_proved : spectralGapWholeParent :=
  ⟨DiscrepancyChildren.spectral_gap_witness_child_proved,
    DiscrepancyChildren.looplessBlockExpectation_correction_child_proved,
    DiscrepancyChildren.signal_norm_correction_child_proved,
    DiscrepancyChildren.spectral_gap_correction_child_proved⟩

end NumStability.HDP.Contract.DiscrepancyParents

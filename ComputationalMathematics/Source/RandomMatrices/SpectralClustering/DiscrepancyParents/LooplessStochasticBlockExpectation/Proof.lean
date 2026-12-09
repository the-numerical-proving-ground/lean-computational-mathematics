import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.DiscrepancyChildren.LooplessBlockSpectrumCorrection
import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.DiscrepancyChildren.LooplessBlockSpectrumWitness
import ComputationalMathematics.Source.RandomVectors.NormConcentration.DiscrepancyChildren.SignalNormCorrectionProof
import ComputationalMathematics.Source.RandomMatrices.Models.DiscrepancyChildren.SpectralGapCorrectionProof
import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.DiscrepancyParents.LooplessStochasticBlockExpectation.Target

/-!
# Witness and complete corrected counterpart

Assemble the separately named child results in the target's declared order.
-/

namespace NumStability.HDP.Contract.DiscrepancyParents

/-- The counterexample and all three components of the corrected counterpart. -/
theorem looplessBlockExpectationWholeParent_proved : looplessBlockExpectationWholeParent :=
  ⟨DiscrepancyChildren.looplessBlockExpectation_witness_child_proved,
    DiscrepancyChildren.looplessBlockExpectation_correction_child_proved,
    DiscrepancyChildren.signal_norm_correction_child_proved,
    DiscrepancyChildren.spectral_gap_correction_child_proved⟩

end NumStability.HDP.Contract.DiscrepancyParents

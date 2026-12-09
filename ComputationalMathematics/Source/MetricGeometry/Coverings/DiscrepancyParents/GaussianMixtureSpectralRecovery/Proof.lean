import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianAllUnitCorrectionProofs
import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianWitnessProofs
import ComputationalMathematics.Source.MetricGeometry.Coverings.DiscrepancyParents.GaussianMixtureSpectralRecovery.Target

/-!
# Witness and all-unit corrected counterpart

Combine the counterexample with the separately specified positive replacement.
-/

namespace NumStability.HDP.Contract.DiscrepancyParents

/-- The theorem's counterexample and its all-unit correction under stronger conditions. -/
theorem gaussianSpectralRecoveryWholeParent_proved : gaussianSpectralRecoveryWholeParent :=
  ⟨DiscrepancyChildren.gaussianSpectralRecovery_witness_child_proved,
    DiscrepancyChildren.GaussianAllUnit.gaussianSpectralRecovery_allUnitCorrection_child_proved⟩

end NumStability.HDP.Contract.DiscrepancyParents

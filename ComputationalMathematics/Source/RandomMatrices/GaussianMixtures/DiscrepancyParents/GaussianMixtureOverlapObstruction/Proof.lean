import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianAllUnitCorrectionProofs
import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianWitnessProofs
import ComputationalMathematics.Source.RandomMatrices.GaussianMixtures.DiscrepancyParents.GaussianMixtureOverlapObstruction.Target

/-!
# Witness and five-stage all-unit corrected counterpart

Combine the counterexample with the separately specified corrected proof stages.
-/

namespace NumStability.HDP.Contract.DiscrepancyParents

/-- the result's counterexample and its corrected five-stage all-unit statement. -/
theorem gaussianMixtureOverlapWholeParent_proved : gaussianMixtureOverlapWholeParent :=
  ⟨DiscrepancyChildren.gaussianMixtureOverlap_witness_child_proved,
    DiscrepancyChildren.GaussianAllUnit.gaussianMixtureOverlap_allUnitCorrection_child_proved⟩

end NumStability.HDP.Contract.DiscrepancyParents

import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianSpectralRecoveryChildren
import ComputationalMathematics.Source.RandomVectors.VectorLaws.DiscrepancyChildren.GaussianOverlapObstructionChildren

/-!
# Gaussian-mixture recovery counterexamples

Both source rows use the same explicit coordinate-supported family. Its joint
law and probability obstruction apply to every data-only direction rule and
every null-measurable success certificate, including a nonempty spectral class.
-/

namespace NumStability.HDP.Contract.DiscrepancyChildren

/-- The theorem's complete analyst counterexample, with all printed hypotheses. -/
theorem gaussianSpectralRecovery_witness_child_proved : GaussianMixtureSpectralRecoveryWitnessTarget := by
  intro A c hA hc
  exact NumStability.HDP.Contract.GaussianMixtureOverlapCounterexample.eventually_dataOnly_counterexample hA hc

/-- The same family refutes the result's final quantitative recovery request. -/
theorem gaussianMixtureOverlap_witness_child_proved : GaussianOverlapObstructionWitnessTarget :=
  gaussianSpectralRecovery_witness_child_proved

end NumStability.HDP.Contract.DiscrepancyChildren

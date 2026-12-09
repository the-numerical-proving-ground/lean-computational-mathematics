import NumStabilityTest.HDP.MatrixSpectra.SVDDefinitionGramSpectra.Target
import ComputationalMathematics.Source.RandomMatrices.SpectralTheory.SVDDefinition.FullGramSpectra

namespace NumStability.HDP.MatrixSpectra.SVDDefinitionGramSpectra

/-- Exact inhabitation of the retained independently reviewed target. -/
theorem target_proved : target :=
  NumStability.HDP.Contract.svd_full_gram_spectra

end NumStability.HDP.MatrixSpectra.SVDDefinitionGramSpectra

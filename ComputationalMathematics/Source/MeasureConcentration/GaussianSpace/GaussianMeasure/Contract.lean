import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianMeasure.Signature
import ComputationalMathematics.HDP.Vector.GaussianDensity

/-!
# The standard Gaussian measure and its density: proof

The density facts are those of `NumStability.HDP.Vector.GaussianDensity`; the probabilities
of events `X ∈ A` follow by pushing the law of `X` forward.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GaussianMeasure

/-- The standard Gaussian measure has the standard Gaussian density in every dimension. -/
theorem gaussian_measure_borel_density : gaussianMeasureBorelDensityStatement := by
  intro n
  dsimp only
  refine ⟨NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n,
    NumStability.HDP.Vector.GaussianDensity.integrable_kernel n,
    NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_eq_withDensity n, ?_⟩
  intro Ω _ P _ X hX hLaw A hA
  constructor
  · calc
      P.real (X ⁻¹' A) = (P.map X).real A := (map_measureReal_apply hX hA).symm
      _ = (NumStability.standardGaussianEuclideanMeasure n).real A := by rw [hLaw.map_eq]
  · exact NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_real_set n A hA

end NumStability.HDP.Contract.GaussianMeasure

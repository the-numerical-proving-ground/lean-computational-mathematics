import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.ContinuousCubeConcentration.Signature
import ComputationalMathematics.HDP.Metric.UnitCube.Concentration
import ComputationalMathematics.HDP.Metric.LipschitzConstants

/-!
# Concentration on the continuous unit cube: proof

The bound is
`NumStability.HDP.Metric.UnitCube.Concentration.exists_universal_realization_bound`, which
transports Gaussian concentration to the uniform law on the cube through the Gaussian
distribution function and covers every dimension, including zero. It is applied with the
optimal Lipschitz constant of `f`, which is attained.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NumStability.HDP.Contract.ContinuousCubeConcentration
open NumStability.HDP.Metric.LipschitzConstants

theorem contract : continuousCubeConcentrationStatement.{u} := by
  obtain ⟨C, hC, hbound⟩ :=
    NumStability.HDP.Metric.UnitCube.Concentration.exists_universal_realization_bound
  refine ⟨C, hC, ?_⟩
  intro n Ω _ P _ X hX hLaw f hne
  let L : ℝ≥0 := ⟨sInf (nonnegativeAdmissible f), sInf_nonnegativeAdmissible_nonneg f hne⟩
  exact hbound n Ω P X hX hLaw f L (lipschitzWith_sInf_nonnegativeAdmissible f hne)

end NumStability.HDP.Contract.ContinuousCubeConcentration

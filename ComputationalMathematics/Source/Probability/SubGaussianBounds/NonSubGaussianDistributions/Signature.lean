import ComputationalMathematics.HDP.Scalar.NonSubGaussian

/-!
# Frozen contract signature for

This proof-free signature uniformly covers the conventional nondegenerate
parameter ranges of all four distribution families named :
positive Poisson and exponential rates, positive Pareto shape and scale, and
arbitrary Cauchy location with positive scale. These explicit universal
binders are a strengthening of the source, which leaves its family parameters
implicit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

def non_sub_gaussian_distributions_contract_type : Prop :=
  (∀ rate : ℝ≥0, 0 < rate →
    NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge
        (poissonMeasure rate) (fun n : ℕ => (n : ℝ)) = ∞) ∧
  (∀ rate : ℝ, 0 < rate →
    NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge
        (expMeasure rate) id = ∞) ∧
  (∀ shape scale : ℝ≥0, 0 < shape → 0 < scale →
    NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge
        (NumStability.HDP.Scalar.SubGaussian.paretoMeasure shape scale) id = ∞) ∧
  (∀ loc : ℝ, ∀ scale : ℝ≥0, 0 < scale →
    NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge
        (NumStability.HDP.Scalar.SubGaussian.cauchyLocationScaleMeasure loc scale)
        id = ∞)

end NumStability.HDP.Contract

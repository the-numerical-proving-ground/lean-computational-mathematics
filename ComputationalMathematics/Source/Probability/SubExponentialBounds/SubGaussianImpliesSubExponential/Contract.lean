import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubGaussianImpliesSubExponential.Signature

/-! Stable source contract for the implication. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar

/-- every variable satisfying one of the four noncentered
sub-gaussian properties is sub-exponential. -/
theorem sg_implies_se_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
      (∃ i : SubGaussian.SubGaussianPropertyKind,
        i ≠ .linearMGF ∧ ∃ K : Real, 0 < K ∧
          SubGaussian.SubGaussianProperty mu X i K) ->
        ∃ K : Real, 0 < K ∧
          SubExponential.SubExponentialProperty mu X .moment K :=
  SubGaussian.property_to_subExponentialMoment

theorem sg_implies_se_contract :
    sg_implies_se_contract_type :=
  sg_implies_se_exact

end NumStability.HDP.Contract

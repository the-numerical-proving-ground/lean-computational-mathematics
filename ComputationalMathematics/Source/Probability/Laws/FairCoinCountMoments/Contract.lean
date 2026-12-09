import ComputationalMathematics.Source.Probability.Laws.FairCoinCountMoments.Signature
import ComputationalMathematics.HDP.Scalar.IndependentSums.FairCoinMoments

/-! contract for the fair-coin count moments in. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.IndependentSums.Hoeffding

/-- if `S_N` is the number of heads in `N`
independent fair coin tosses, then `E S_N = N / 2` and
`Var(S_N) = N / 4`. -/
theorem sn_moments
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ι → Ω → Bool}
    (_hN : 0 < Fintype.card ι)
    (hB : ∀ i, Measurable (B i))
    (hIndep : iIndepFun B μ)
    (hLaw : ∀ i, Measure.map (B i) μ = fairBernoulliPMF.toMeasure) :
    (∫ ω, ∑ i, bernoulliIndicator (B i ω) ∂μ) =
        (Fintype.card ι : ℝ) / 2 ∧
      Var[fun ω ↦ ∑ i, bernoulliIndicator (B i ω); μ] =
        (Fintype.card ι : ℝ) / 4 :=
  NumStability.HDP.Scalar.IndependentSums.FairCoinMoments.fairBernoulliSum_mean_variance
    hB hIndep hLaw

/-- The implementation inhabits the frozen source-facing signature. -/
theorem sn_moments_contract :
    sn_moments_contract_type := by
  intro ι Ω _ _ μ _ B hN hB hIndep hLaw
  exact sn_moments hN hB hIndep hLaw

end NumStability.HDP.Contract

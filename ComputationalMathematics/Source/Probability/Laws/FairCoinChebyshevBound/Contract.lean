import ComputationalMathematics.Source.Probability.Laws.FairCoinChebyshevBound.Signature
import ComputationalMathematics.HDP.Scalar.IndependentSums.FairCoinChebyshev

/-! contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.IndependentSums.Hoeffding

/-- Chebyshev's `4/N` bound for at least
`3N/4` heads. -/
theorem fair_coin_chebyshev_bound
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ι → Ω → Bool}
    (hN : 0 < Fintype.card ι)
    (hB : ∀ i, Measurable (B i))
    (hIndep : iIndepFun B μ)
    (hLaw : ∀ i, Measure.map (B i) μ = fairBernoulliPMF.toMeasure) :
    μ.real {ω | ∑ i, bernoulliIndicator (B i ω) ≥
        (3 / 4 : ℝ) * (Fintype.card ι : ℝ)} ≤
      μ.real {ω | |∑ i, bernoulliIndicator (B i ω) -
        (Fintype.card ι : ℝ) / 2| ≥
          (Fintype.card ι : ℝ) / 4} ∧
    μ.real {ω | |∑ i, bernoulliIndicator (B i ω) -
        (Fintype.card ι : ℝ) / 2| ≥
          (Fintype.card ι : ℝ) / 4} ≤
      4 / (Fintype.card ι : ℝ) :=
  NumStability.HDP.Scalar.IndependentSums.FairCoinChebyshev.fairBernoulliSum_chebyshev
    hN hB hIndep hLaw

/-- The implementation inhabits the frozen signature. -/
theorem fair_coin_chebyshev_bound_contract : fair_coin_chebyshev_bound_contract_type := by
  intro ι Ω _ _ μ _ B hN hB hIndep hLaw
  exact fair_coin_chebyshev_bound hN hB hIndep hLaw

end NumStability.HDP.Contract

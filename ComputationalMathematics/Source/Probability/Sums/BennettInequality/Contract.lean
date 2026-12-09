import ComputationalMathematics.Source.Probability.Sums.BennettInequality.Signature

/-! Stable source wrapper for,. -/

namespace NumStability.HDP.Contract

theorem bennett_inequality_exact :
    bennett_inequality_contract_type := by
  intro ι Ω _ _ μ _ X K hK hX hInt hBound hIndep t ht
  constructor
  · intro hVariance
    exact
      NumStability.HDP.Scalar.IndependentSums.Bennett.bennettTail_eq_zero_of_variance_eq_zero
        hK hX hBound hVariance ht
  · intro _
    exact NumStability.HDP.Scalar.IndependentSums.Bennett.bennettTail
      hK hX hInt hBound hIndep ht.le

theorem bennett_inequality_contract :
    bennett_inequality_contract_type :=
  bennett_inequality_exact

end NumStability.HDP.Contract

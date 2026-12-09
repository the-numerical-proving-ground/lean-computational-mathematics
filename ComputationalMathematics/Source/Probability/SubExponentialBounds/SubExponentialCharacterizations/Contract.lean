import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialCharacterizations.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential
open NumStability.HDP.Scalar.IndependentSums.Bernstein

/-- the four absolute-value sub-exponential properties are
equivalent up to an absolute factor, and centering adds the local MGF property
for `X` itself. -/
theorem sub_exponential_characterizations_exact :
    ∃ C : Real, 1 <= C ∧
      ∀ {Omega : Type*} [MeasurableSpace Omega]
        {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
        (∀ i j : SubExponentialPropertyKind, ∀ {Ki : Real},
          0 < Ki -> SubExponentialProperty mu X i Ki ->
            ∃ Kj : Real, 0 < Kj ∧ Kj <= C * Ki ∧
              SubExponentialProperty mu X j Kj) ∧
        ((Integrable X mu ∧ (∫ omega, X omega ∂mu) = 0) ->
          (∀ {K2 : Real}, 0 < K2 ->
            SubExponentialProperty mu X .moment K2 ->
              ∃ K5 : Real, 0 < K5 ∧ K5 <= C * K2 ∧
                SubExponentialLinearMGF mu X K5) ∧
          (∀ {K5 : Real}, 0 < K5 ->
            SubExponentialLinearMGF mu X K5 ->
              ∃ K2 : Real, 0 < K2 ∧ K2 <= C * K5 ∧
                SubExponentialProperty mu X .moment K2)) :=
  subExponentialCharacterization_uniform

theorem sub_exponential_characterizations_contract :
    sub_exponential_characterizations_contract_type :=
  sub_exponential_characterizations_exact

end NumStability.HDP.Contract

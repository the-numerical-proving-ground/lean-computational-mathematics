import ComputationalMathematics.Source.Probability.SubExponentialBounds.EffectiveSubExponentialEquivalence.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

/-- the tail, moment, local absolute-MGF, and one-point
absolute-MGF conditions are quantitatively equivalent with an absolute factor. -/
theorem effective_sub_exponential_equivalence_exact :
    ∃ C : Real, 1 <= C ∧
      ∀ {Omega : Type*} [MeasurableSpace Omega]
        {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
        ∀ i j : SubExponentialPropertyKind, ∀ {Ki : Real},
          0 < Ki -> SubExponentialProperty mu X i Ki ->
            ∃ Kj : Real, 0 < Kj ∧ Kj <= C * Ki ∧
              SubExponentialProperty mu X j Kj := by
  obtain ⟨C, hC, hAll⟩ := subExponentialCharacterization_uniform
  refine ⟨C, hC, ?_⟩
  intro Omega _ mu _ X i j Ki hKi hProp
  exact (hAll (mu := mu) (X := X)).1 i j hKi hProp

theorem effective_sub_exponential_equivalence_contract :
    effective_sub_exponential_equivalence_contract_type :=
  effective_sub_exponential_equivalence_exact

end NumStability.HDP.Contract

import ComputationalMathematics.HDP.Scalar.SubExponentialPropertyThreeGauge

/-! Frozen contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

def sub_exponential_gauge_definition_contract_type : Prop :=
  ∀ {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
    (PsiOnePropertyThreeGauge mu X < (⊤ : ENNReal) ↔
      ∃ i : SubExponentialPropertyKind, ∃ K : Real,
        0 < K ∧ SubExponentialProperty mu X i K) ∧
      PsiOnePropertyThreeGauge mu X =
        sInf {t : ENNReal | PsiOnePropertyThreeAdmissible mu X t}

end NumStability.HDP.Contract

import ComputationalMathematics.HDP.Scalar.SubExponential

/-! Frozen contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

def psi_one_gauge_infimum_contract_type : Prop :=
  ∀ {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (X : Omega -> Real),
    PsiOneGauge mu X = sInf {t : ENNReal | PsiOneAdmissible mu X t}

end NumStability.HDP.Contract

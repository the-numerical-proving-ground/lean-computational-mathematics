import ComputationalMathematics.Source.Probability.SubExponentialBounds.PsiOneGaugeInfimum.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

/-- the `psi_1` gauge is the infimum of its positive finite
scales satisfying the displayed exponential-moment bound. -/
theorem psi_one_gauge_infimum_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      (mu : Measure Omega) (X : Omega -> Real),
      PsiOneGauge mu X = sInf {t : ENNReal | PsiOneAdmissible mu X t} := by
  intro Omega _ mu X
  rfl

theorem psi_one_gauge_infimum_contract :
    psi_one_gauge_infimum_contract_type :=
  psi_one_gauge_infimum_exact

end NumStability.HDP.Contract

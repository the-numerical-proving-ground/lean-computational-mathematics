import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Rademacher Psi Two Gauge statement. -/

namespace NumStability.HDP.Contract

def rademacher_psi_two_gauge_contract_type : Prop :=
  NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge
      NumStability.HDP.Scalar.SubGaussian.rademacherPsiTwoLaw id =
    ENNReal.ofReal (1 / Real.sqrt (Real.log 2))

end NumStability.HDP.Contract

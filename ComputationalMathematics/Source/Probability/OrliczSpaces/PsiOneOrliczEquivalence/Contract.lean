import ComputationalMathematics.Source.Probability.OrliczSpaces.PsiOneOrliczEquivalence.Signature

/-! Stable contract for. -/

namespace NumStability.HDP.Contract

open MeasureTheory

theorem psi_one_orlicz_equivalence_exact :
    psi_one_orlicz_equivalence_contract_type := by
  intro Ω _ μ _ X hX
  exact ⟨
    NumStability.HDP.Scalar.SubExponential.psiTwoOrliczGauge_eq_psiTwoGauge hX,
    NumStability.HDP.Scalar.SubExponential.psiTwoOrliczMember_iff_psiTwoMember hX⟩

theorem psi_one_orlicz_equivalence_contract :
    psi_one_orlicz_equivalence_contract_type := by
  exact psi_one_orlicz_equivalence_exact

end NumStability.HDP.Contract

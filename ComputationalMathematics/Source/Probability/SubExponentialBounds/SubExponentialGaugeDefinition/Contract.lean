import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialGaugeDefinition.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

/-- finiteness of the property-(c) gauge is equivalent to
satisfying any one of --(d), and that gauge is the infimum
of the positive property-(c) scales.  Display's distinct property-(d)
infimum remains represented by `psi_one_gauge_infimum_exact`. -/
theorem sub_exponential_gauge_definition_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
      (PsiOnePropertyThreeGauge mu X < (⊤ : ENNReal) ↔
        ∃ i : SubExponentialPropertyKind, ∃ K : Real,
          0 < K ∧ SubExponentialProperty mu X i K) ∧
        PsiOnePropertyThreeGauge mu X =
          sInf {t : ENNReal | PsiOnePropertyThreeAdmissible mu X t} := by
  intro Omega _ mu _ X
  constructor
  · constructor
    · intro hGauge
      obtain ⟨K, hK, hProperty⟩ := psiOnePropertyThreeGauge_finite_iff.mp hGauge
      exact ⟨.absoluteMGF, K, hK, hProperty⟩
    · rintro ⟨i, K, hK, hProp⟩
      obtain ⟨C, hC, hAll⟩ := subExponentialCharacterization_uniform
      obtain ⟨K3, hK3, hK3Bound, hProperty⟩ :=
        (hAll (mu := mu) (X := X)).1 i .absoluteMGF hK hProp
      exact psiOnePropertyThreeGauge_finite_iff.mpr ⟨K3, hK3, hProperty⟩
  · rfl

theorem sub_exponential_gauge_definition_contract :
    sub_exponential_gauge_definition_contract_type :=
  sub_exponential_gauge_definition_exact

end NumStability.HDP.Contract

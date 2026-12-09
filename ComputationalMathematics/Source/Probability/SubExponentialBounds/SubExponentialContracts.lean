import ComputationalMathematics.HDP.Scalar.SubExponential.Basic
import ComputationalMathematics.Source.Probability.Inequalities.LocalMGFTaylorControl.Signature

/-!
# Sub-exponential source aliases

Source-correspondence declarations extracted from the reusable scalar producer.
-/

noncomputable section

open Filter Set TopologicalSpace
open MeasureTheory
open ProbabilityTheory
open scoped Topology ENNReal

namespace NumStability.HDP.Scalar.SubExponential
theorem remark279_contract :
    NumStability.HDP.Contract.local_mgf_taylor_control_contract_type := by
  refine ⟨remark279Law, (fun x : ℝ => x), remark279Law_probability, ?_⟩
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · simpa using remark279_mean
  constructor
  · simpa using remark279_second_moment
  constructor
  · simpa using remark279_local_taylor
  constructor
  · intro lam
    exact remark279_exp_mgf_lt_one
  · intro lam
    exact remark279_exp_mgf_not_integrable

end NumStability.HDP.Scalar.SubExponential

namespace NumStability.HDP.Contract

/-- Stable source-facing alias for the local Orlicz-function interface. -/
def orlicz_function : Type :=
  NumStability.HDP.Scalar.SubExponential.OrliczFunction

/-- Stable source-facing alias for the Luxemburg/Orlicz norm-space model. -/
def orlicz_norm_space
    {Ω : Type*} [MeasurableSpace Ω]
    (ψ : NumStability.HDP.Scalar.SubExponential.OrliczFunction)
    (μ : Measure Ω) :
    NumStability.HDP.Scalar.SubExponential.OrliczNormSpaceModelData ψ μ :=
  NumStability.HDP.Scalar.SubExponential.orliczNormSpaceModel ψ μ

/-- Moment growth for a centered variable gives a two-sided MGF bound. -/
theorem se_moment_to_mgf
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hCenter : Integrable X μ ∧ (∫ ω, X ω ∂μ) = 0)
    (hLp : NumStability.HDP.Scalar.SubExponential.LpMomentGrowth μ X K)
    (lam : ℝ) (hsmall : |lam| ≤ (4 * Real.exp 1 * K)⁻¹) :
    Integrable (fun ω => Real.exp (lam * X ω)) μ ∧
      (∫ ω, Real.exp (lam * X ω) ∂μ) ≤
        Real.exp (2 * (Real.exp 1 * (lam * K)) ^ 2) :=
  NumStability.HDP.Scalar.SubExponential.momentToMGF hK hCenter hLp lam hsmall

/-- A two-sided MGF bound gives absolute moment growth. -/
theorem se_mgf_to_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hMGF : NumStability.HDP.Scalar.SubExponential.TwoSidedMGFBound μ X K C) :
    NumStability.HDP.Scalar.SubExponential.LpMomentGrowth μ X
      (2 * Real.exp C * K) :=
  NumStability.HDP.Scalar.SubExponential.mgfToMoment hK hC hMGF

/-! Sub Exponential Contracts. -/
theorem subexponential_properties_parameter_conversion
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ i j : NumStability.HDP.Scalar.SubExponential.SubExponentialPropertyKind,
        ∀ {Ki : ℝ}, 0 < Ki →
          NumStability.HDP.Scalar.SubExponential.SubExponentialProperty μ X i Ki →
            ∃ Kj : ℝ, 0 < Kj ∧ Kj ≤ C * Ki ∧
              NumStability.HDP.Scalar.SubExponential.SubExponentialProperty μ X j Kj := by
  exact NumStability.HDP.Scalar.SubExponential.subExponentialCharacterization

/-! Sub Exponential Contracts. -/
theorem subweibull_properties_parameter_conversion
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ i j : NumStability.HDP.Scalar.SubExponential.SubWeibullPropertyKind,
        ∀ {Ki : ℝ}, 0 < Ki →
          NumStability.HDP.Scalar.SubExponential.SubWeibullProperty μ X α i Ki →
            ∃ Kj : ℝ, 0 < Kj ∧ Kj ≤ C * Ki ∧
              NumStability.HDP.Scalar.SubExponential.SubWeibullProperty μ X α j Kj := by
  exact NumStability.HDP.Scalar.SubExponential.subWeibullCharacterization hα

/-! Sub Exponential Contracts. -/
theorem local_mgf_taylor_remainder_bound : local_mgf_taylor_control_contract_type := by
  exact NumStability.HDP.Scalar.SubExponential.remark279_contract

/-! Sub Exponential Contracts. -/
theorem power_orlicz_gauge_formula :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (ψ : NumStability.HDP.Scalar.SubExponential.OrliczFunction)
      (μ : Measure Ω) (p : NNReal),
      0 < p →
      (∀ x : ℝ, 0 ≤ x → ψ x = x ^ (p : ℝ)) →
      (∀ X : Ω → ℝ, AEStronglyMeasurable X μ →
        NumStability.HDP.Scalar.SubExponential.orliczGauge ψ μ X =
          eLpNorm X (p : ENNReal) μ) ∧
      (∀ X : Ω → ℝ, AEStronglyMeasurable X μ →
        (NumStability.HDP.Scalar.SubExponential.orliczMember ψ μ X ↔
          MemLp X (p : ENNReal) μ)) := by
  exact NumStability.HDP.Scalar.SubExponential.powerOrliczCoincidence

/-! Sub Exponential Contracts. -/
theorem psi_one_gauge_eq_orlicz_gauge
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) :
    NumStability.HDP.Scalar.SubExponential.orliczMember
        NumStability.HDP.Scalar.SubExponential.psiTwoOrliczFunction μ X ↔
      NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X < ∞ := by
  exact NumStability.HDP.Scalar.SubExponential.psiTwoOrliczMember_iff_psiTwoMember hX

/-!
variables and the sub-exponential norm).  The gauge is the canonical producer;
this alias records that finiteness of the gauge is exactly property (d) of
 for some positive parameter. -/
theorem sub_exponential_contracts
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} :
    NumStability.HDP.Scalar.SubExponential.PsiOneGauge μ X < ∞ ↔
      ∃ K : ℝ, 0 < K ∧
        NumStability.HDP.Scalar.SubExponential.SubExponentialOnePointMGF μ X K :=
  NumStability.HDP.Scalar.SubExponential.psiOneGauge_finite_iff

/-!
infimum of the scales `t > 0` at which `𝔼 exp (|X| / t) ≤ 2`. -/
theorem psi_one_gauge_infimum_formula
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) :
    NumStability.HDP.Scalar.SubExponential.PsiOneGauge μ X =
      sInf {t : ℝ≥0∞ |
        NumStability.HDP.Scalar.SubExponential.PsiOneAdmissible μ X t} :=
  rfl

/-!
squared): `‖X²‖_{ψ₁} = ‖X‖²_{ψ₂}`, together with the iff form. -/
theorem square_subexponential_iff_subgaussian
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) :
    (NumStability.HDP.Scalar.SubExponential.PsiOneGauge μ (fun ω => X ω ^ 2) < ∞ ↔
        NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X < ∞) ∧
      NumStability.HDP.Scalar.SubExponential.PsiOneGauge μ (fun ω => X ω ^ 2) =
        NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X ^ 2 :=
  ⟨NumStability.HDP.Scalar.SubExponential.psiOneGauge_sq_lt_top_iff hX,
    NumStability.HDP.Scalar.SubExponential.psiOneGauge_sq_eq_psiTwoGauge_sq hX⟩

/-!
gauge of the Orlicz function `exp x - 1` is the sub-exponential norm. -/
theorem sub_exponential_contracts_hpsi1
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) :
    NumStability.HDP.Scalar.SubExponential.orliczGauge
        NumStability.HDP.Scalar.SubExponential.psiOneOrliczFunction μ X =
      NumStability.HDP.Scalar.SubExponential.PsiOneGauge μ X :=
  NumStability.HDP.Scalar.SubExponential.psiOneOrliczGauge_eq_psiOneGauge hX

/-!
sub-exponential): if `X` and `Y` are sub-gaussian then `XY` is sub-exponential
and `‖XY‖_{ψ₁} ≤ ‖X‖_{ψ₂} ‖Y‖_{ψ₂}`. -/
theorem subgaussian_product_psi_one_bound
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X < ∞)
    (hY : NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ Y < ∞) :
    NumStability.HDP.Scalar.SubExponential.PsiOneGauge
        μ (fun ω => X ω * Y ω) < ∞ ∧
      NumStability.HDP.Scalar.SubExponential.PsiOneGauge
          μ (fun ω => X ω * Y ω) ≤
        NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X *
          NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ Y :=
  ⟨NumStability.HDP.Scalar.SubExponential.psiOneGauge_mul_lt_top hX hY,
    NumStability.HDP.Scalar.SubExponential.psiOneGauge_mul_le hX hY⟩


end NumStability.HDP.Contract

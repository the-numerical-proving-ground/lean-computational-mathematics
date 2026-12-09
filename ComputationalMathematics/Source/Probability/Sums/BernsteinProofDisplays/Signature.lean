import Mathlib.Probability.Moments.Basic
import ComputationalMathematics.HDP.Scalar.SubExponential

/-!
# Frozen contract signatures for Bernstein proof displays

This file is intentionally proof-free. It records and
The stated relation from the proof of Bernstein's inequality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubExponential

def bernstein_proof_displays_contract_type : Prop :=
  ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ},
    (Finset.univ : Finset ι).Nonempty →
      (∀ i, Measurable (X i)) →
        (∀ i, Integrable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0) →
          (∀ i, PsiOneGauge μ (X i) < ∞) →
            iIndepFun X μ →
              ∀ {lam t : ℝ}, 0 < lam → 0 ≤ t →
                μ {ω | ∑ i, X i ω ≥ t} ≤
                  ENNReal.ofReal (Real.exp (-(lam * t))) *
                    ∏ i, ∫⁻ ω,
                      ENNReal.ofReal (Real.exp (lam * X i ω)) ∂μ

def centered_psi_one_local_mgf_positive_window_specification : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ι → Ω → ℝ} (hne : (Finset.univ : Finset ι).Nonempty),
      (∀ i, Measurable (X i)) →
        (∀ i, Integrable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0) →
        (∀ i, PsiOneGauge μ (X i) < ∞) →
        iIndepFun X μ →
        ∀ {lam : ℝ},
          let K := Finset.univ.sup' hne
            (fun i => (PsiOneGauge μ (X i)).toReal)
          0 < K → |lam| ≤ c / K →
            ∀ i, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ ∧
              (∫ ω, Real.exp (lam * X i ω) ∂μ) ≤
                Real.exp
                  (C * lam ^ 2 * (PsiOneGauge μ (X i)).toReal ^ 2)

/-- Effective-domain form of. Clearing the nonnegative
maximum gauge removes the source's undefined `c / 0` boundary; when the
maximum gauge is zero, the window is correctly unbounded. -/
def bernstein_proof_displays_effectiveWindow_contract_type : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ι → Ω → ℝ} (hne : (Finset.univ : Finset ι).Nonempty),
      (∀ i, Measurable (X i)) →
        (∀ i, Integrable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0) →
        (∀ i, PsiOneGauge μ (X i) < ∞) →
        iIndepFun X μ →
        ∀ {lam : ℝ},
          let K := Finset.univ.sup' hne
            (fun i => (PsiOneGauge μ (X i)).toReal)
          |lam| * K ≤ c →
            ∀ i, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ ∧
              (∫ ω, Real.exp (lam * X i ω) ∂μ) ≤
                Real.exp
                  (C * lam ^ 2 * (PsiOneGauge μ (X i)).toReal ^ 2)

end NumStability.HDP.Contract

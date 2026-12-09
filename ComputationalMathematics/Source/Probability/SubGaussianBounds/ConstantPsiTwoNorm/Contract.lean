import ComputationalMathematics.Source.Probability.SubGaussianBounds.ConstantPsiTwoNorm.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering

/-! Stable source contract for the constant `ψ₂` bound. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

/-!  proof body: a constant random variable has `ψ₂` norm
bounded by an absolute constant times its magnitude. -/
theorem constant_psi2 :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Omega : Type*} [MeasurableSpace Omega]
        {mu : Measure Omega} [IsProbabilityMeasure mu]
        (a : ℝ),
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm mu
            (fun _ : Omega => a) ≤ ENNReal.ofReal (C * |a|) := by
  refine ⟨2, by norm_num, ?_⟩
  intro Omega _ mu _ a
  simpa [NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm] using
    (NumStability.HDP.Scalar.SubGaussian.psiTwoGauge_const_le_two_mul_abs
      (Ω := Omega) (μ := mu) a)

theorem constant_psi2_contract :
    constant_psi2_contract_type := by
  exact constant_psi2

end NumStability.HDP.Contract

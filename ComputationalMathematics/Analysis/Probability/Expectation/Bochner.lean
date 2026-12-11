import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Compatibility of coordinate expectations with Bochner integrals -/

noncomputable section

open MeasureTheory

namespace NumStability.LebesgueExpectation

theorem finiteFirstMoment_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) : FiniteFirstMoment μ f := by
  simpa only [FiniteFirstMoment, Real.norm_eq_abs] using
    (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral

theorem expectation_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    expectation μ f = ∫ ω, f ω ∂μ :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

theorem coordinateExpectation_eq_integral {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} {X : Ω → ι → κ → ℝ}
    (hX : Integrable X μ) : coordinateExpectation μ X = ∫ ω, X ω ∂μ := by
  ext r s
  have hr : Integrable (fun ω => X ω r) μ := hX.eval r
  have hrs : Integrable (fun ω => X ω r s) μ := hr.eval s
  rw [show coordinateExpectation μ X r s = expectation μ (fun ω => X ω r s) from rfl,
    expectation_eq_integral hrs]
  rw [eval_integral (fun i => hX.eval i), eval_integral (fun i => hr.eval i)]

end NumStability.LebesgueExpectation

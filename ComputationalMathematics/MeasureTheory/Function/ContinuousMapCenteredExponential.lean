import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual compact continuous-function expectation and centered exponential continuity

The genuine compact continuous-map inclusion into original
L1 and actual integral continuity prove continuity of the actual mean. Genuine
joint evaluation and compact-open currying prove continuity of the actual centered
exponential function in the original uniform norm. No mean or MGF limit profile
is supplied. Every finite Borel measure is allowed, including the zero measure.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace NumStability.MeasureTheory.Function.ContinuousMapCenteredExponential

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- The actual expectation is continuous in the original compact uniform norm. -/
theorem continuous_mean : Continuous (fun f : C(M,ℝ) => ∫ p, f p ∂μ) := by
  have h : Continuous (fun f : C(M,ℝ) =>
      ∫ p, (ContinuousMap.toLp (E := ℝ) (1 : ℝ≥0∞) μ ℝ f) p ∂μ) :=
    MeasureTheory.continuous_integral.comp (ContinuousMap.toLp (E := ℝ) (1 : ℝ≥0∞) μ ℝ).continuous
  convert h using 1
  funext f
  exact (integral_congr_ae (ContinuousMap.coeFn_toLp (p := (1 : ℝ≥0∞)) μ (𝕜 := ℝ) f)).symm

/-- Actual centered exponential moments are continuous under the original
uniform topology, for every fixed REAL exponential parameter. -/
theorem continuous_centered_exp_integral (r : ℝ) :
    Continuous (fun f : C(M,ℝ) =>
      ∫ p, Real.exp (r*(f p-∫ q, f q ∂μ)) ∂μ) := by
  let Φ : C(M,ℝ) → C(M,ℝ) := fun f =>
    ⟨fun p => Real.exp (r*(f p-∫ q, f q ∂μ)),
      Real.continuous_exp.comp (continuous_const.mul (f.continuous.sub continuous_const))⟩
  have hΦ : Continuous Φ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : C(M,ℝ) × M => Real.exp (r*(z.1 z.2-∫ q, z.1 q ∂μ)))
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_eval.sub ((continuous_mean μ).comp continuous_fst)))
  exact (continuous_mean μ).comp hΦ

end NumStability.MeasureTheory.Function.ContinuousMapCenteredExponential

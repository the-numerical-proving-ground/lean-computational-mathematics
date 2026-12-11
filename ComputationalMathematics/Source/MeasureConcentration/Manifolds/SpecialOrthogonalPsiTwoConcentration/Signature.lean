import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.RealScaleGauge
import Mathlib.Probability.HasLaw

/-!
# `ψ₂` concentration on `SO(n)`

There is one absolute constant `C > 0` such that for every `n ≥ 1` (including `SO(1)`), every
random matrix `X` whose law is the Haar probability of `SO(n)` (unnormalized Frobenius metric
and its Borel σ-algebra) and every function `f` with a nonnegative Lipschitz constant, `f(X)`
is integrable, `f(X) - E f(X)` is sub-Gaussian, and
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √n`, where `‖f‖_Lip` is the optimal nonnegative Lipschitz
constant (possibly zero). The proposition is definitionally the same as
`SpecialOrthogonalHaarLawConcentration.Statement`; it is stated here alongside the real-scale
`ψ₂` gauge of `NumStability.HDP.Scalar.SubGaussian.RealScaleGauge`.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.SpecialOrthogonalPsiTwoConcentration
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
/-- The Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- `ψ₂` concentration on `SO(n)` with one absolute constant, for every random matrix with the
Haar law and every Lipschitz function, at the optimal Lipschitz constant. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → SpecialOrthogonal n), Measurable X →
      HasLaw X (probabilityHaar n) P →
      ∀ f : SpecialOrthogonal n → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        Integrable Y P ∧
        IsSubGaussian P (fun ω => Y ω - ∫ z, Y z ∂P) ∧
        PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)
end NumStability.HDP.Contract.SpecialOrthogonalPsiTwoConcentration

import ComputationalMathematics.HDP.Vector.Gaussian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear functionals of a standard Gaussian vector

Let `X = (X₁, …, Xₙ)` have independent standard normal coordinates (any `n`, including
`n = 0`) and let `f : ℝⁿ → ℝ` be linear. Then `f(x) = ∑ xᵢ uᵢ` for some vector `u`, and
`f(X)` has the centered normal law with variance `‖u‖²`; it is integrable with mean zero and
vanishes almost surely when `‖u‖ = 0`. When `‖u‖ > 0`, writing `φ(t) = e^{-t²/2} / √(2π)`,
the standardized variable `f(X) / ‖u‖` satisfies
`(1/t - 1/t³) φ(t) ≤ P(f(X) / ‖u‖ ≥ t) ≤ φ(t) / t` for every `t > 0` and
`P(f(X) / ‖u‖ ≥ t) ≤ φ(t)` for `t ≥ 1`; the corresponding bounds for `f(X)` itself, at scale
`σ = ‖u‖`, are stated as well.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract

/-- Every linear functional of a standard Gaussian vector is a centered normal variable with
variance `‖u‖²`, where `u` is its coefficient vector, and satisfies the standard upper and
lower Gaussian tail bounds, both after standardization and for `f(X)` itself at scale `‖u‖`. -/
def gaussianLinearFunctionalsStatement : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ),
    NumStability.HDP.Vector.Gaussian.IsStandardNormal μ X →
    ∀ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
    ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ i, x i * u i) ∧
      HasLaw (fun ω => f (WithLp.toLp 2 (fun i => X i ω)))
        (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) μ ∧
      Integrable (fun ω => f (WithLp.toLp 2 (fun i => X i ω))) μ ∧
      (∫ ω, f (WithLp.toLp 2 (fun i => X i ω)) ∂μ) = 0 ∧
      (‖u‖ = 0 → ∀ᵐ ω ∂μ, f (WithLp.toLp 2 (fun i => X i ω)) = 0) ∧
      (0 < ‖u‖ →
        ((∀ t : ℝ, 0 < t →
          (1 / t - 1 / t ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(t ^ 2) / 2) ≤ μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω)) / ‖u‖} ∧
          μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω)) / ‖u‖} ≤
            (1 / t) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) ∧
         (∀ t : ℝ, 1 ≤ t → μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω)) / ‖u‖} ≤
           (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))) ∧
        ((∀ t : ℝ, 0 < t →
          (‖u‖ / t - ‖u‖ ^ 3 / t ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(t ^ 2) / (2 * ‖u‖ ^ 2)) ≤ μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω))} ∧
          μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω))} ≤
            (‖u‖ / t) * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(t ^ 2) / (2 * ‖u‖ ^ 2))) ∧
         (∀ t : ℝ, ‖u‖ ≤ t → μ.real {ω | t ≤ f (WithLp.toLp 2 (fun i => X i ω))} ≤
           (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / (2 * ‖u‖ ^ 2)))))

end NumStability.HDP.Contract

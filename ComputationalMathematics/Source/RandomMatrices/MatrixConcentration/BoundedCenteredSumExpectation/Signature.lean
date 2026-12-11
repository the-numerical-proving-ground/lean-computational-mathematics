import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Expectation of a sum of bounded independent centered random variables

Let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable, independent, centered real random
variables on a probability space with `|Xᵢ| ≤ K` almost surely for a real number `K`. Then
`Xᵢ`, `Xᵢ²`, `∑ᵢ Xᵢ`, `|∑ᵢ Xᵢ|` and `(∑ᵢ Xᵢ)²` are integrable,
`𝔼 |∑ᵢ Xᵢ| ≤ √(𝔼 (∑ᵢ Xᵢ)²)`, `𝔼 (∑ᵢ Xᵢ)² = ∑ᵢ 𝔼 Xᵢ²`, and hence
`𝔼 |∑ᵢ Xᵢ| ≤ √(∑ᵢ 𝔼 Xᵢ²)`. For `N = 0` all sums and moments are zero.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The bound `𝔼 |∑ᵢ Xᵢ| ≤ √(𝔼 (∑ᵢ Xᵢ)²) = √(∑ᵢ 𝔼 Xᵢ²)` for bounded, independent, centered real
random variables on an arbitrary probability space, with the required integrability. -/
def boundedCenteredSumExpectationStatement : Prop :=
  ∀ (N : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → ℝ) (K : ℝ),
    (∀ i, Measurable (X i)) →
    iIndepFun X μ →
    (∀ i, (∫ ω, X i ω ∂μ) = 0) →
    (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K) →
      (∀ i, Integrable (X i) μ ∧ Integrable (fun ω => (X i ω) ^ 2) μ) ∧
      Integrable (fun ω => ∑ i, X i ω) μ ∧
      Integrable (fun ω => |∑ i, X i ω|) μ ∧
      Integrable (fun ω => (∑ i, X i ω) ^ 2) μ ∧
      ((∫ ω, |∑ i, X i ω| ∂μ) ≤
        Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ)) ∧
      ((∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
        ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) ∧
      (Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) =
        Real.sqrt (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)) ∧
      ((∫ ω, |∑ i, X i ω| ∂μ) ≤
        Real.sqrt (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ))

end NumStability.HDP.Contract

import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaDefs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.Basic

/-!
# Matrix Bernstein parameter optimization

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, independent (`iIndepFun`), centered, and
almost surely bounded in operator norm by a real number `K`. Put `S = ∑ᵢ Xᵢ`,
`V = ∑ᵢ 𝔼 Xᵢ²`, `v = ‖V‖`, `Y = λ_max(S)` and `Y⁻ = λ_max(-S)`. Then `Xᵢ` and `Xᵢ²` are
integrable, `Y` and `Y⁻` are almost everywhere measurable, `∑ᵢ 𝔼 (-Xᵢ)² = V`, and
`‖S‖ = max(Y, Y⁻)` almost surely. For every `t ≥ 0`, with the event measures
`p₊ = μ {Y ≥ t}`, `p₋ = μ {Y⁻ ≥ t}`, `p = μ {‖S‖ ≥ t}` in `ℝ≥0∞` and `D = v + K t / 3`:
* the events `{Y ≥ t}` and `{Y⁻ ≥ t}` are null-measurable and `p ≤ p₊ + p₋`;
* for every `λ > 0` with `λ K < 3`, with `g = (λ² / 2) / (1 - λ K / 3)`, the functions
  `exp(λ Y)` and `exp(λ Y⁻)` are integrable and `p₊, p₋ ≤ n exp(-λ t + g v)`;
* if `t, v, K > 0`, the parameter `λ = t / D` is admissible and `-λ t + g v = -(t² / 2) / D`;
* if `D ≠ 0`, then `p₊, p₋ ≤ n exp(-(t² / 2) / D)` and `p ≤ 2 n exp(-(t² / 2) / D)`;
* if `v = 0` or `K = 0`, then `S = 0` almost surely, all three measures equal `1` for `t = 0`
  and `0` for `t > 0`;
* for `t = 0`, `p₊ ≤ 1`, `p₋ ≤ 1` and `p = 1`.

Real right-hand sides enter through `ENNReal.ofReal`. Matrix expectations are entrywise
Lebesgue expectations (`coordinateExpectation`) and the operator norm is the coordinate formula
`realMatrixCoordinateOperatorNorm`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixBernsteinParameterOptimization
open NumStability.HDP.Matrix.RealSpectral
open NumStability.LebesgueExpectation

/-- Laplace-transform tail bounds for `λ_max(±S)`, the choice of the parameter, the resulting
Bernstein tail bounds and the degenerate cases, with probabilities as measures of events. -/
def Statement : Prop :=
  ∀ n N : ℕ, 0 < n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) →
      iIndepFun X μ →
      (∀ i, (coordinateExpectation μ (X i)) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
      let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
      let V : RealMatrix n := ∑ i, coordinateExpectation μ (fun ω => (X i ω) ^ 2)
      let v := NumStability.realMatrixCoordinateOperatorNorm V
      let Y : Ω → ℝ := fun ω => largestEigenvalue (S ω)
      let Yneg : Ω → ℝ := fun ω => largestEigenvalue (-S ω)
      (∀ i, Integrable (X i) μ) ∧
      (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) ∧
      AEMeasurable Y μ ∧ AEMeasurable Yneg μ ∧
      (∑ i, coordinateExpectation μ (fun ω => (-X i ω) ^ 2)) = V ∧
      (∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (S ω) = max (Y ω) (Yneg ω)) ∧
      ∀ t : ℝ, 0 ≤ t →
        let pplus := μ {ω | t ≤ Y ω}
        let pminus := μ {ω | t ≤ Yneg ω}
        let pnorm := μ {ω | t ≤ NumStability.realMatrixCoordinateOperatorNorm (S ω)}
        let D := v + K * t / 3
        NullMeasurableSet {ω | t ≤ Y ω} μ ∧
        NullMeasurableSet {ω | t ≤ Yneg ω} μ ∧
        pnorm ≤ pplus + pminus ∧
        (∀ lam : ℝ, 0 < lam → |lam| * K < 3 →
          let g := (lam ^ 2 / 2) / (1 - |lam| * K / 3)
          Integrable (fun ω => Real.exp (lam * Y ω)) μ ∧
          Integrable (fun ω => Real.exp (lam * Yneg ω)) μ ∧
          pplus ≤ ENNReal.ofReal ((n : ℝ) * Real.exp (-lam * t + g * v)) ∧
          pminus ≤ ENNReal.ofReal ((n : ℝ) * Real.exp (-lam * t + g * v))) ∧
        ((0 < t ∧ 0 < v ∧ 0 < K) →
          let lam := t / D
          0 < lam ∧ |lam| * K < 3 ∧
          -lam * t + ((lam ^ 2 / 2) / (1 - |lam| * K / 3)) * v =
            -(t ^ 2 / 2) / D) ∧
        (D ≠ 0 →
          pplus ≤ ENNReal.ofReal ((n : ℝ) * Real.exp (-(t ^ 2 / 2) / D)) ∧
          pminus ≤ ENNReal.ofReal ((n : ℝ) * Real.exp (-(t ^ 2 / 2) / D)) ∧
          pnorm ≤ ENNReal.ofReal ((2 : ℝ) * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / D))) ∧
        ((v = 0 ∨ K = 0) →
          (∀ᵐ ω ∂μ, S ω = 0) ∧
          (t = 0 → pplus = 1 ∧ pminus = 1 ∧ pnorm = 1) ∧
          (0 < t → pplus = 0 ∧ pminus = 0 ∧ pnorm = 0)) ∧
        (t = 0 → pplus ≤ 1 ∧ pminus ≤ 1 ∧ pnorm = 1)

end NumStability.HDP.Contract.MatrixBernsteinParameterOptimization

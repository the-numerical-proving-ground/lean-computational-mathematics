import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

/-!
# Ahlswede–Winter tail bound with the tail probability as a measure

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, independent (`iIndepFun`), centered, and
almost surely bounded in operator norm by a real number `K`. For every `t ≥ 0`, with
`D = ∑ᵢ ‖𝔼 Xᵢ²‖ + K t / 3` and `p = μ {‖∑ᵢ Xᵢ‖ ≥ t}` in `ℝ≥0∞`: if `D ≠ 0` then
`p ≤ ENNReal.ofReal (2 n exp(-(t² / 2) / D))`, and if `D = 0` then `p = 1` for `t = 0` and
`p = 0` for `t > 0`.

Expectations are entrywise Lebesgue expectations (`coordinateExpectation`) and the operator
norm is the coordinate formula `realMatrixCoordinateOperatorNorm`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.AhlswedeWinterTailMeasure

open NumStability.LebesgueExpectation

/-- The Ahlswede–Winter tail bound with `iIndepFun` independence, entrywise expectations and
the tail probability measured in `ℝ≥0∞`, including the degenerate case `D = 0`. -/
def Statement : Prop :=
  ∀ (n N : ℕ), 0 < n →
    letI : MeasurableSpace (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → NumStability.HDP.Matrix.RealSpectral.RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.HDP.Matrix.RealSpectral.RawSymmetric (X i ω)) →
      iIndepFun X μ →
      (∀ i, (coordinateExpectation μ (X i)) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        let V := ∑ i, NumStability.realMatrixCoordinateOperatorNorm (coordinateExpectation μ (fun ω => (X i ω) ^ 2))
        let D := V + K * t / 3
        let p := μ {ω | t ≤ NumStability.realMatrixCoordinateOperatorNorm (∑ i, X i ω)}
        (D = 0 → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
          (D ≠ 0 → p ≤ ENNReal.ofReal ((2 : ℝ) * (n : ℝ) * Real.exp (-((t ^ 2 / 2) / D))))


end NumStability.HDP.Contract.AhlswedeWinterTailMeasure

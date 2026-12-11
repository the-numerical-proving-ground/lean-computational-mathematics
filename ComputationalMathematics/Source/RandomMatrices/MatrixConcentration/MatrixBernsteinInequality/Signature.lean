import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Matrix Bernstein inequality

Let `n ≥ 1` and let `X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real
`n × n` matrices that are almost surely symmetric, independent (`iIndepFun`), centered, and
almost surely bounded in operator norm by a real number `K`. For every `t ≥ 0`, with
`v = ‖∑ᵢ 𝔼 Xᵢ²‖`, `D = v + K t / 3` and `p = ℙ(‖∑ᵢ Xᵢ‖ ≥ t)`: if `D ≠ 0` then
`p ≤ 2 n exp(-(t² / 2) / D)`, and if `D = 0` then `p = 1` for `t = 0` and `p = 0` for `t > 0`;
no value is assigned to a division by zero.

Expectations are Bochner integrals, the probability is real-valued, and the norm is
`realMatrixOperatorNorm`, the operator norm of the matrix acting on Euclidean space.
-/

set_option backward.isDefEq.respectTransparency false

universe u
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

/-- The matrix Bernstein inequality `ℙ(‖∑ᵢ Xᵢ‖ ≥ t) ≤ 2 n exp(-(t² / 2) / (v + K t / 3))` for
bounded, centered, independent symmetric random matrices, with the degenerate case
`v + K t / 3 = 0` stated separately. -/
def matrixBernsteinInequalityStatement : Prop :=
  ∀ (n N : ℕ), 0 < n →
    letI : NormedSpace ℝ (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → NumStability.HDP.Matrix.RealSpectral.RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.HDP.Matrix.RealSpectral.RawSymmetric (X i ω)) →
      iIndepFun X μ →
      (∀ i, (∫ ω, X i ω ∂μ) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        let v := NumStability.realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)
        let D := v + K * t / 3
        let p := μ.real {ω | t ≤ NumStability.realMatrixOperatorNorm (∑ i, X i ω)}
        (D = 0 → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
          (D ≠ 0 → p ≤ (2 : ℝ) * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / D))

end NumStability.HDP.Contract

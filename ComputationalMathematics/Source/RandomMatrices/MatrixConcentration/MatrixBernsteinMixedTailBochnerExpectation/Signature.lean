import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Mixed-tail matrix Bernstein inequality with Bochner expectations

There is an absolute constant `c > 0` with the following property. Let `n ≥ 1` and let
`X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real `n × n` matrices that are
almost surely symmetric, independent (`iIndepFun`), centered, and almost surely bounded in
operator norm by a real number `K`. Then `Xᵢ` and `Xᵢ²` are integrable, and for every `t ≥ 0`,
with `v = ‖∑ᵢ 𝔼 Xᵢ²‖` and `p = ℙ(‖∑ᵢ Xᵢ‖ ≥ t)`: if `v ≠ 0` and `K ≠ 0` then
`p ≤ 2 n exp(-c min(t² / v, t / K))`, and if `v = 0` or `K = 0` then `p = 1` for `t = 0` and
`p = 0` for `t > 0`.

Expectations are Bochner integrals, the probability is real-valued, and the operator norm is
the coordinate formula `realMatrixCoordinateOperatorNorm`.
-/

set_option backward.isDefEq.respectTransparency false

universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixBernsteinMixedTailBochnerExpectation

/-- The mixed-tail matrix Bernstein inequality `ℙ(‖∑ᵢ Xᵢ‖ ≥ t) ≤ 2 n exp(-c min(t² / v, t / K))`
with Bochner expectations, together with the degenerate cases `v = 0` or `K = 0`. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n N : ℕ), 0 < n →
      letI : NormedSpace ℝ (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) :=
        Matrix.normedSpace
      letI : MeasurableSpace (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) :=
        borel _
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin N → Ω → NumStability.HDP.Matrix.RealSpectral.RealMatrix n)
        (K : ℝ),
        (∀ i, Measurable (X i)) →
        (∀ i, ∀ᵐ ω ∂μ,
          NumStability.HDP.Matrix.RealSpectral.RawSymmetric (X i ω)) →
        iIndepFun X μ →
        (∀ i, (∫ ω, X i ω ∂μ) = 0) →
        (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
        (∀ i, Integrable (X i) μ) ∧
        (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) ∧
        ∀ t : ℝ, 0 ≤ t →
          let v := NumStability.realMatrixCoordinateOperatorNorm
            (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)
          let p := μ.real
            {ω | t ≤ NumStability.realMatrixCoordinateOperatorNorm (∑ i, X i ω)}
          ((v = 0 ∨ K = 0) → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
            ((v ≠ 0 ∧ K ≠ 0) →
              p ≤ (2 : ℝ) * (n : ℝ) *
                Real.exp (-(c * min (t ^ 2 / v) (t / K))))

end NumStability.HDP.Contract.MatrixBernsteinMixedTailBochnerExpectation

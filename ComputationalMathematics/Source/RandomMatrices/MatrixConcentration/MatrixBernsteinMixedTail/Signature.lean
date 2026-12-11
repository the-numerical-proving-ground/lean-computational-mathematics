import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

/-!
# Mixed-tail matrix Bernstein inequality

There is an absolute constant `c > 0` with the following property. Let `n ≥ 1` and let
`X₁, …, X_N` (any `N`, including `N = 0`) be measurable random real `n × n` matrices that are
almost surely symmetric, independent (`iIndepFun`), centered, and almost surely bounded in
operator norm by a real number `K`. Then every entry of `Xᵢ` and of `Xᵢ²` has a finite first
absolute moment, and for every `t ≥ 0`, with `v = ‖∑ᵢ 𝔼 Xᵢ²‖` and `p = ℙ(‖∑ᵢ Xᵢ‖ ≥ t)`:
if `v ≠ 0` and `K ≠ 0` then `p ≤ 2 n exp(-c min(t² / v, t / K))`, and if `v = 0` or `K = 0`
then `p = 1` for `t = 0` and `p = 0` for `t > 0`.

Expectations are entrywise Lebesgue expectations (`coordinateExpectation`), the probability
is real-valued, the operator norm is the supremum of `‖A x‖` over Euclidean unit vectors `x`
written in coordinates, and the square of a matrix is written out entrywise (`Square`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixBernsteinMixedTail

open NumStability.LebesgueExpectation

/-- The square of a matrix written entrywise: `(Square A) r s = ∑ⱼ A r j * A j s`. -/
def Square {n : ℕ} (A : NumStability.HDP.Matrix.RealSpectral.RealMatrix n) :
    NumStability.HDP.Matrix.RealSpectral.RealMatrix n :=
  fun r s => ∑ j, A r j * A j s

/-- The mixed-tail matrix Bernstein inequality `ℙ(‖∑ᵢ Xᵢ‖ ≥ t) ≤ 2 n exp(-c min(t² / v, t / K))`
with entrywise expectations and entrywise matrix squares, together with the degenerate cases
`v = 0` or `K = 0`. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n N : ℕ), 0 < n →
      letI : MeasurableSpace (NumStability.HDP.Matrix.RealSpectral.RealMatrix n) :=
        borel _
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin N → Ω → NumStability.HDP.Matrix.RealSpectral.RealMatrix n)
        (K : ℝ),
        (∀ i, Measurable (X i)) →
        (∀ i, ∀ᵐ ω ∂μ,
          NumStability.HDP.Matrix.RealSpectral.RawSymmetric (X i ω)) →
        iIndepFun X μ →
        (∀ i, coordinateExpectation μ (X i) = 0) →
        (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
        (∀ i r s, FiniteFirstMoment μ (fun ω => X i ω r s)) ∧
        (∀ i r s, FiniteFirstMoment μ (fun ω => Square (X i ω) r s)) ∧
        ∀ t : ℝ, 0 ≤ t →
          let v := NumStability.realMatrixCoordinateOperatorNorm
            (∑ i, coordinateExpectation μ (fun ω => Square (X i ω)))
          let p := μ.real
            {ω | t ≤ NumStability.realMatrixCoordinateOperatorNorm (∑ i, X i ω)}
          ((v = 0 ∨ K = 0) → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
            ((v ≠ 0 ∧ K ≠ 0) →
              p ≤ (2 : ℝ) * (n : ℝ) *
                Real.exp (-(c * min (t ^ 2 / v) (t / K))))

end NumStability.HDP.Contract.MatrixBernsteinMixedTail

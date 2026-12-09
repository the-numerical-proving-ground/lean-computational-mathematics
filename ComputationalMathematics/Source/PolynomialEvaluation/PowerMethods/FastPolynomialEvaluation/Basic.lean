import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.PolynomialEvaluation.Horner.Horner.Basic

/-!
# FastPolynomialEvaluation Basic

Canonical destination for material split out of
the related development by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Polynomial

namespace NumStability

/-- the first
preprocessed coefficient in the displayed quartic evaluation scheme. -/
noncomputable def QuarticAlphaZero (aFour aThree : ℝ) : ℝ :=
  (aThree / aFour - 1) / 2

/-- The auxiliary coefficient `β` in the displayed quartic scheme. -/
noncomputable def QuarticBeta (aFour aThree aTwo : ℝ) : ℝ :=
  aTwo / aFour -
    QuarticAlphaZero aFour aThree *
      (QuarticAlphaZero aFour aThree + 1)

/-- The coefficient `α₁` in the displayed quartic scheme. -/
noncomputable def QuarticAlphaOne
    (aFour aThree aTwo aOne : ℝ) : ℝ :=
  aOne / aFour -
    QuarticAlphaZero aFour aThree *
      QuarticBeta aFour aThree aTwo

/-- The coefficient `α₂` in the displayed quartic scheme. -/
noncomputable def QuarticAlphaTwo
    (aFour aThree aTwo aOne : ℝ) : ℝ :=
  QuarticBeta aFour aThree aTwo -
    2 * QuarticAlphaOne aFour aThree aTwo aOne

/-- The coefficient `α₃` in the displayed quartic scheme. -/
noncomputable def QuarticAlphaThree
    (aFour aThree aTwo aOne aZero : ℝ) : ℝ :=
  aZero / aFour -
    QuarticAlphaOne aFour aThree aTwo aOne *
      (QuarticAlphaOne aFour aThree aTwo aOne +
        QuarticAlphaTwo aFour aThree aTwo aOne)

/-- The shared quadratic intermediate
`y = (x + α₀) * x + α₁` in the quartic scheme. -/
noncomputable def quarticQuadraticStage
    (aFour aThree aTwo aOne x : ℝ) : ℝ :=
  (x + QuarticAlphaZero aFour aThree) * x +
    QuarticAlphaOne aFour aThree aTwo aOne

/-- The displayed fast quartic evaluator
`((y + x + α₂) * y + α₃) * α₄`, with `α₄ = a₄`. -/
noncomputable def QuarticFastEval
    (aFour aThree aTwo aOne aZero x : ℝ) : ℝ :=
  let y := quarticQuadraticStage aFour aThree aTwo aOne x
  ((y + x + QuarticAlphaTwo aFour aThree aTwo aOne) * y +
      QuarticAlphaThree aFour aThree aTwo aOne aZero) * aFour

/-- Runtime additions/subtractions in the preprocessed quartic scheme. -/
def QuarticAdditions : ℕ := 5

/-- Runtime multiplications in the preprocessed quartic scheme. -/
def QuarticMultiplications : ℕ := 3

/-- the quartic
coefficient formulas give an evaluator identically equal to the original
quartic.  The only source side condition is the displayed `a₄ ≠ 0`. -/
theorem quartic_fast_eval_eq
    (aFour aThree aTwo aOne aZero x : ℝ) (haFour : aFour ≠ 0) :
    QuarticFastEval aFour aThree aTwo aOne aZero x =
      aFour * x ^ 4 + aThree * x ^ 3 + aTwo * x ^ 2 +
        aOne * x + aZero := by
  simp only [QuarticFastEval, quarticQuadraticStage,
    QuarticAlphaThree, QuarticAlphaTwo,
    QuarticAlphaOne, QuarticBeta,
    QuarticAlphaZero]
  field_simp [haFour]
  ring

/-- The source's exact runtime comparison: after preprocessing, the quartic
scheme uses three multiplications and five additions, versus four of each for
ordinary Horner evaluation. -/
theorem quartic_runtime_counts :
    QuarticMultiplications = 3 ∧
      QuarticAdditions = 5 ∧
      QuarticMultiplications < 4 ∧
      4 < QuarticAdditions := by
  norm_num [QuarticMultiplications, QuarticAdditions]

/-- Coefficient data for the nine-operation quintic kernel used in the
Knuth--Eve construction. -/
structure QuinticData where
  t : ℝ
  alphaOne : ℝ
  qOne : ℝ
  qZero : ℝ
  alphaTwo : ℝ
  gammaTwo : ℝ

/-- The shared-intermediate quintic kernel.  Its straight-line evaluation is

* `z = x - t`, `s = z*z`;
* `q = qOne*z + qZero`;
* `(q*(s-alphaTwo)+gammaTwo)*(s-alphaOne)`.

Thus the kernel has exactly five additions/subtractions and four
multiplications. -/
def QuinticData.eval (d : QuinticData) (x : ℝ) : ℝ :=
  let z := x - d.t
  let s := z * z
  let q := d.qOne * z + d.qZero
  (q * (s - d.alphaTwo) + d.gammaTwo) * (s - d.alphaOne)

/-- Runtime additions/subtractions in the shared-intermediate quintic kernel. -/
def QuinticAdditions : ℕ := 5

/-- Runtime multiplications in the shared-intermediate quintic kernel. -/
def QuinticMultiplications : ℕ := 4

/-- Evaluate the remaining lower coefficients by ordinary Horner updates
after the fast quintic prefix has been evaluated. -/
def quinticPrefixHorner
    (d : QuinticData) (lowerCoeffsDesc : List ℝ) (x : ℝ) : ℝ :=
  lowerCoeffsDesc.foldl (hornerStep x) (d.eval x)

/-- Runtime additions/subtractions for the fast quintic prefix followed by
the ordinary Horner suffix. -/
def FastDescAdditions (lowerCoeffsDesc : List ℝ) : ℕ :=
  QuinticAdditions + lowerCoeffsDesc.length

/-- Runtime multiplications for the fast quintic prefix followed by the
ordinary Horner suffix. -/
def FastDescMultiplications (lowerCoeffsDesc : List ℝ) : ℕ :=
  QuinticMultiplications + lowerCoeffsDesc.length

/-- The total operation count is `2n - 1`, hence strictly below Horner's
`2n`, for degree `n = 5 + lowerCoeffsDesc.length`. -/
theorem FastDesc_operation_count_lt_two_mul_degree
    (lowerCoeffsDesc : List ℝ) :
    FastDescAdditions lowerCoeffsDesc +
        FastDescMultiplications lowerCoeffsDesc <
      2 * (5 + lowerCoeffsDesc.length) := by
  simp [FastDescAdditions, FastDescMultiplications,
    QuinticAdditions, QuinticMultiplications]
  omega

end NumStability

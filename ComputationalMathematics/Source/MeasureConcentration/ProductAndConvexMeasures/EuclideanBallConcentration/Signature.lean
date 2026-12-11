import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concentration on the Euclidean ball of radius `√n`

There is one absolute constant `C > 0` such that, for every dimension `n` (including `n = 0`,
where the ball is a point), every random point `X` of the closed ball of radius `√n` in `ℝⁿ`
whose law is the uniform measure (Lebesgue measure conditioned on the ball), and every
Lipschitz function `f` on the ball, `f(X)` is integrable and
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip`. Here `‖f‖_Lip` is the optimal nonnegative Lipschitz
constant of `f` for the Euclidean distance on the ball (possibly zero); `f` need not be
defined outside the ball, and no integrability is assumed.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.EuclideanBallConcentration

open MeasureTheory
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ` with its `L²` metric and Lebesgue measure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed ball of radius `√n` about the origin, as a type; a single point when `n = 0`. -/
abbrev Ball (n : ℕ) := Metric.closedBall (0 : E n) (Real.sqrt (n : ℝ))

/-- The uniform law on the closed ball: Lebesgue measure conditioned on the ball. -/
def uniformClosedBallLaw (n : ℕ) : Measure (E n) :=
  ProbabilityTheory.cond (volume : Measure (E n))
    (Metric.closedBall (0 : E n) (Real.sqrt (n : ℝ)))

/-- The concentration bound with constant `C`, for every dimension, every random point of the
ball with the uniform law and every Lipschitz function on the ball. Integrability of `f(X)`
is part of the conclusion, and the scale is the optimal Lipschitz constant. -/
def RealizationBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Ball n),
    Measurable X →
    P.map (fun ω => (X ω : E n)) = uniformClosedBallLaw n →
    ∀ f : Ball n → ℝ, (nonnegativeAdmissible f).Nonempty →
      Integrable (fun ω => f (X ω)) P ∧
      PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ≤
        ENNReal.ofReal (C * sInf (nonnegativeAdmissible f))

/-- Concentration on the ball of radius `√n`, with one absolute constant for all
dimensions. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ RealizationBound.{u} C

end NumStability.HDP.Contract.EuclideanBallConcentration

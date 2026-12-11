import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# An integral representation of the logarithm

For every `x > 0`, the function `t ↦ 1/(1 + t) - 1/(x + t)` is Lebesgue integrable on `(0, ∞)`
and `∫_{(0, ∞)} (1/(1 + t) - 1/(x + t)) dt = log x`. The improper integral over the half-line is
expressed as a Lebesgue integral over the open interval `(0, ∞)`, and integrability is part of
the conclusion, so the value is not a default value of a non-integrable function. No formula is
claimed for `x ≤ 0`.
-/

namespace NumStability.HDP.Contract
open MeasureTheory

/-- The formula `log x = ∫_{(0, ∞)} (1/(1 + t) - 1/(x + t)) dt` for every `x > 0`, together with
integrability of the integrand. -/
def logarithmIntegralRepresentationStatement : Prop :=
  ∀ x : ℝ, 0 < x →
    IntegrableOn (fun t : ℝ => 1 / (1 + t) - 1 / (x + t))
      (Set.Ioi (0 : ℝ)) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + t) - 1 / (x + t)) = Real.log x

end NumStability.HDP.Contract

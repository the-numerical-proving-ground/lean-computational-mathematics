import Mathlib.Probability.CDF
import ComputationalMathematics.HDP.Metric.Concentration

/-!
# Medians of real random variables

For a real random variable `Y` on a probability space, `IsMedian P Y M` holds exactly
when `P(Y ≤ M) ≥ 1/2` and `P(Y ≥ M) ≥ 1/2`. Every measurable real random variable
has a median. Medians need not be unique, and no particular median is chosen.
-/
noncomputable section
universe u
open MeasureTheory
namespace NumStability.HDP.Contract.Median
open NumStability.HDP.Metric.Concentration

/-- For every measurable real random variable `Y`: `IsMedian P Y M` is equivalent to
the two closed half-probability inequalities, and a median exists. -/
def medianCharacterizationAndExistenceStatement : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ), Measurable Y →
      (∀ M : ℝ, IsMedian P Y M ↔
        (1 / 2 : ℝ) ≤ P.real {ω | Y ω ≤ M} ∧
        (1 / 2 : ℝ) ≤ P.real {ω | M ≤ Y ω}) ∧
      ∃ M : ℝ, IsMedian P Y M

end NumStability.HDP.Contract.Median

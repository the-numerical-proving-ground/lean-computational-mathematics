import ComputationalMathematics.HDP.Scalar.IndependentSums.PoissonChernoff

/-! contracts for and display. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

/-- The Poisson upper-tail estimate stated in. -/
theorem poisson_upper_tail_chernoff_formula
    (rate : ℝ≥0) {t : ℝ} (ht : (rate : ℝ) < t) :
    (poissonMeasure rate).real {n : ℕ | t ≤ (n : ℝ)} ≤
      Real.exp (-(rate : ℝ)) *
        ((Real.exp 1 * (rate : ℝ) / t) ^ t) :=
  NumStability.HDP.Scalar.IndependentSums.PoissonChernoff.poissonChernoffUpper
    rate ht

/-- Display, exposed separately at its printed locator. -/
theorem poisson_upper_chernoff
    (rate : ℝ≥0) {t : ℝ} (ht : (rate : ℝ) < t) :
    (poissonMeasure rate).real {n : ℕ | t ≤ (n : ℝ)} ≤
      Real.exp (-(rate : ℝ)) *
        ((Real.exp 1 * (rate : ℝ) / t) ^ t) :=
  poisson_upper_tail_chernoff_formula rate ht

end NumStability.HDP.Contract

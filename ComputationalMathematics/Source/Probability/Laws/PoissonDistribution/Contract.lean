import ComputationalMathematics.HDP.Scalar.LimitTheorems.Basic

/-! Stable contract for the Poisson-law definition. -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace NumStability.HDP.Contract

/-- Stable source-facing alias for the local Poisson law interface. -/
noncomputable def poisson_mass_function_formula (rate : ℝ≥0) : Measure ℕ :=
  NumStability.HDP.Scalar.LimitTheorems.poissonLaw rate

/-- the point mass of the Poisson law with rate `rate`. -/
theorem poisson_distribution (rate : ℝ≥0) (k : ℕ) :
    poisson_mass_function_formula rate {k} =
      ENNReal.ofReal
        (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ k / Nat.factorial k) := by
  exact NumStability.HDP.Scalar.LimitTheorems.poissonLaw_mass rate k

end NumStability.HDP.Contract

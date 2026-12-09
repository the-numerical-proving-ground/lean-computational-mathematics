import ComputationalMathematics.Source.Optimization.Models.FormulationTarget

/-! # Formulation (1.1 -/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The explicit feasibility-and-comparison form of the constrained minimum. -/
theorem constrainedMinimum_iff_feasible_and_le : constrainedMinimumFeasibilityEquivalence := by
  unfold constrainedMinimumFeasibilityEquivalence
  aesop

end ComputationalMathematics.Source.Optimization.Problems

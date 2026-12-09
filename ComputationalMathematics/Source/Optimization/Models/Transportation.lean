import ComputationalMathematics.Source.Optimization.Models.TransportationTarget

/-! # Transportation model (1.3-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The set-based and explicit presentations of the transportation minimum agree. -/
theorem transportationMinimum_iff_feasible_and_le : transportationMinimumFeasibilityEquivalence := by
  unfold transportationMinimumFeasibilityEquivalence
  aesop

end ComputationalMathematics.Source.Optimization.Problems

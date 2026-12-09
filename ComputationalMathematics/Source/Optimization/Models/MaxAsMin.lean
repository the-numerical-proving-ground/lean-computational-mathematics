import ComputationalMathematics.Source.Optimization.Models.MaxAsMinTarget

/-! # Maximization as minimization-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- Maximizing a function is minimizing its pointwise negative. -/
theorem maxAsMin : maxAsMinTarget := by
  unfold maxAsMinTarget
  aesop

end ComputationalMathematics.Source.Optimization.Problems

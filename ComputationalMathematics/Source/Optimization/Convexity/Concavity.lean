import ComputationalMathematics.Source.Optimization.Convexity.ConcavityTarget

/-!
# Concavity

This file proves the definition that a function is concave exactly
when its pointwise negative is convex.
-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- A function is concave on a set exactly when its pointwise negative is convex there. -/
theorem concavityDefinition : concavityDefinitionTarget := by
  intro n s f
  constructor
  · exact ConcaveOn.neg
  · intro h
    have h' := h.neg
    change ConcaveOn ℝ s (fun x => -(-f x)) at h'
    simpa only [neg_neg] using h'

end ComputationalMathematics.Source.Optimization.Problems

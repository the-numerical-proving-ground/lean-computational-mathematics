import ComputationalMathematics.Optimization.Convex.Euclidean

/-!
# Linear-function convexity target
-/

open scoped BigOperators

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- Every affine scalar function `x ↦ cᵀx + α` is convex. -/
def linearFunctionConvexTarget : Prop :=
  ∀ {n : ℕ} (c : Fin n → ℝ) (α : ℝ),
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => (∑ i, c i * x i) + α)

end ComputationalMathematics.Source.Optimization.Problems

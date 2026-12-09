import ComputationalMathematics.Optimization.Convex.Euclidean

/-!
# Convex-function inequality target
-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- together with convexity of the domain, is equivalent to
convexity of a real-valued function on that domain. -/
def convexFunctionConvexOnEquivalence : Prop :=
  ∀ {n : ℕ} (s : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ s f ↔
      Convex ℝ s ∧
        ∀ x ∈ s, ∀ y ∈ s, ∀ α : ℝ,
          0 ≤ α → α ≤ 1 →
            f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y

end ComputationalMathematics.Source.Optimization.Problems

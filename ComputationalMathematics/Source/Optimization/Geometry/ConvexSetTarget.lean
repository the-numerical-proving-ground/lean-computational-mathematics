import ComputationalMathematics.Optimization.Convex.Euclidean

/-!
# Convex-set definition target
-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The source's segment formulation of convexity agrees with Mathlib's
two-weight formulation over finite-dimensional real space. -/
def convexSetDefinitionTarget : Prop :=
  ∀ {n : ℕ} (s : Set (Fin n → ℝ)),
    Convex ℝ s ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ α : ℝ,
        0 ≤ α → α ≤ 1 → α • x + (1 - α) • y ∈ s

end ComputationalMathematics.Source.Optimization.Problems

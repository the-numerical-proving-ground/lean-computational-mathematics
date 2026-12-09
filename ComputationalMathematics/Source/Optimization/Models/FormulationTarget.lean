import ComputationalMathematics.Optimization.Modeling.Basic

/-!
# Formulation target
-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The constrained minimum notation is equivalent to explicitly
requiring feasibility and comparison with every feasible point. -/
def constrainedMinimumFeasibilityEquivalence : Prop :=
  ∀ {n : ℕ} {ι : Type} (f : (Fin n → ℝ) → ℝ)
    (c : ι → (Fin n → ℝ) → ℝ) (E I : Set ι) (x : Fin n → ℝ),
    (x ∈ {z | (∀ i ∈ E, c i z = 0) ∧ ∀ i ∈ I, 0 ≤ c i z} ∧
        ∀ y ∈ {z | (∀ i ∈ E, c i z = 0) ∧ ∀ i ∈ I, 0 ≤ c i z}, f x ≤ f y) ↔
      ((∀ i ∈ E, c i x = 0) ∧ (∀ i ∈ I, 0 ≤ c i x) ∧
        ∀ y, ((∀ i ∈ E, c i y = 0) ∧ ∀ i ∈ I, 0 ≤ c i y) → f x ≤ f y)

end ComputationalMathematics.Source.Optimization.Problems

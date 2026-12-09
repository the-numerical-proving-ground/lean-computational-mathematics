import ComputationalMathematics.Optimization.Convex.Basic

/-!
# Concavity target

Proof-free target for the printed definition that a function is concave when
its negative is convex.
-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The proof-free proposition corresponding to the definition of concavity. -/
def concavityDefinitionTarget : Prop :=
  ∀ {n : ℕ} (s : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
    ConcaveOn ℝ s f ↔ ConvexOn ℝ s (fun x => -f x)

end ComputationalMathematics.Source.Optimization.Problems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euclidean neighborhoods as Minkowski sums

For every `n`, every set `A ⊆ ℝⁿ` and every `ε > 0`, the closed `ε`-neighborhood
`{x | ∃ y ∈ A, ‖x - y‖ ≤ ε}` equals the Minkowski sum `A + ε B`, where `B` is the
closed unit ball. Points of `ℝⁿ` are functions `Fin n → ℝ`, and the Euclidean norm
is written explicitly as the square root of a sum of squares.
-/

open scoped BigOperators

namespace NumStability.HDP.Contract

/-- For `ε > 0`, the closed `ε`-neighborhood of any `A ⊆ ℝⁿ` equals
`{a + ε b | a ∈ A, ‖b‖ ≤ 1}`, with the Euclidean norm written in coordinates. -/
def euclideanNeighborhoodMinkowskiSumStatement : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → ℝ)) (ε : ℝ), 0 < ε →
    {x : Fin n → ℝ | ∃ y ∈ A, Real.sqrt (∑ i, (x i - y i) ^ 2) ≤ ε} =
      {x : Fin n → ℝ | ∃ a ∈ A, ∃ b : Fin n → ℝ,
        Real.sqrt (∑ i, (b i) ^ 2) ≤ 1 ∧ ∀ i, x i = a i + ε * b i}

end NumStability.HDP.Contract

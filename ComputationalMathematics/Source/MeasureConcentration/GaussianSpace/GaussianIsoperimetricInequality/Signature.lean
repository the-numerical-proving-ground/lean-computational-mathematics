import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Vector.GaussianNeighborhoods
import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# The Gaussian isoperimetric inequality

Let `γₙ` be the standard Gaussian measure on `ℝⁿ` (any `n`, including `n = 0`), and for a set
`A` and `ε > 0` let `A_ε = {x | ∃ y ∈ A, dist x y ≤ ε}` be its closed `ε`-neighborhood. For
every subset `A`, measurable or not (measures of arbitrary sets are outer measures):
`A_ε` is `γₙ`-null-measurable and has the same measure as the open neighborhood
`{x | ∃ y ∈ A, dist x y < ε}`; and every half-space `H = {x | ⟪a, x⟫ ≤ b}` (any `a`,
including `a = 0`) with `γₙ(H) = γₙ(A)` satisfies `γₙ(H_ε) ≤ γₙ(A_ε)`.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace NumStability.HDP.Contract.GaussianIsoperimetricInequality

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The standard Gaussian measure on `ℝⁿ`. -/
abbrev gamma (n : ℕ) := NumStability.standardGaussianEuclideanMeasure n

/-- The closed half-space `{x | ⟪a, x⟫ ≤ b}`. -/
def affineHalfspace (n : ℕ) (a : Euclidean n) (b : ℝ) : Set (Euclidean n) :=
  {x | inner ℝ a x ≤ b}

/-- The closed `ε`-neighborhood of `A`: points at distance at most `ε` from some point
of `A`. -/
abbrev witnessedNeighborhood {n : ℕ} (A : Set (Euclidean n)) (ε : ℝ) :=
  NumStability.HDP.Metric.closedRadiusNeighborhood A ε

/-- The open `ε`-neighborhood of `A`: points at distance less than `ε` from some point
of `A`. -/
def strictNeighborhood {n : ℕ} (A : Set (Euclidean n)) (ε : ℝ) : Set (Euclidean n) :=
  {x | ∃ y ∈ A, dist x y < ε}

/-- For every subset `A` and `ε > 0`, the closed `ε`-neighborhood is null-measurable for the
Gaussian measure and has the same Gaussian measure as the open `ε`-neighborhood. -/
def allSubsetNeighborhoodCompletion : Prop :=
  ∀ (n : ℕ) (A : Set (Euclidean n)) (ε : ℝ), 0 < ε →
    NullMeasurableSet (witnessedNeighborhood A ε) (gamma n) ∧
    gamma n (witnessedNeighborhood A ε) = gamma n (strictNeighborhood A ε)

/-- For every subset `A`, every `ε > 0` and every half-space `H` with the same Gaussian
measure as `A`, the `ε`-neighborhood of `H` has Gaussian measure at most that of the
`ε`-neighborhood of `A`. -/
def allSubsetHalfspaceComparison : Prop :=
  ∀ (n : ℕ) (A : Set (Euclidean n)) (ε : ℝ), 0 < ε →
    ∀ (a : Euclidean n) (b : ℝ),
      gamma n (affineHalfspace n a b) = gamma n A →
      gamma n (witnessedNeighborhood (affineHalfspace n a b) ε) ≤
        gamma n (witnessedNeighborhood A ε)

/-- The Gaussian isoperimetric inequality for all subsets, all dimensions and all
half-spaces, together with the measurability of neighborhoods. -/
def gaussianIsoperimetricInequalityStatement : Prop :=
  allSubsetNeighborhoodCompletion ∧ allSubsetHalfspaceComparison

end NumStability.HDP.Contract.GaussianIsoperimetricInequality

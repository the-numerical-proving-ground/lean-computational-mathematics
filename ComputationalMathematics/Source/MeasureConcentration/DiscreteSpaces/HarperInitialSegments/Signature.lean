import ComputationalMathematics.HDP.Metric.Hamming.Neighborhoods

/-!
# Harper's vertex-isoperimetric inequality for initial segments

Order `{0,1}ⁿ` by weight (the number of ones) and, at equal weight, by the first
differing coordinate, the word with a one there coming first. For `n ≥ 1` and every
`m ≤ 2ⁿ`, the initial segment formed by the first `m` words has exactly `m`
elements, and for every set `A` of cardinality `m` and every radius `r ≥ 0` its
closed `r`-neighborhood for the normalized Hamming distance has at most as many
points as the closed `r`-neighborhood of `A`. The segment depends only on `m`, not on
`A` or `r`. Uniqueness of minimizers is not asserted, nor that initial segments are
Hamming balls.
-/

noncomputable section
open scoped Classical
namespace NumStability.HDP.Contract.HarperInitialSegments
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming

/-- The set of coordinates at which a binary word equals one. -/
def support {n : ℕ} (x : BinaryWord n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = 1)

/-- The weight of a binary word: the number of its coordinates equal to one. -/
def weight {n : ℕ} (x : BinaryWord n) : ℕ := (support x).card

/-- `x` precedes `y` in the lexicographic order in which one comes before zero: at the
first coordinate where they differ, `x` has a one and `y` a zero. -/
def lexEarlier {n : ℕ} (x y : BinaryWord n) : Prop :=
  ∃ j : Fin n, (∀ i : Fin n, i < j → x i = y i) ∧ x j = 1 ∧ y j = 0

/-- The simplicial order on `{0,1}ⁿ`: smaller weight first, and at equal weight the
order `lexEarlier`. -/
def simplicialLT {n : ℕ} (x y : BinaryWord n) : Prop :=
  weight x < weight y ∨ (weight x = weight y ∧ lexEarlier x y)

/-- The rank of a word in the simplicial order: the number of words strictly before
it. -/
def simplicialRank {n : ℕ} (x : BinaryWord n) : ℕ :=
  (Finset.univ.filter (fun y : BinaryWord n => simplicialLT y x)).card

/-- The initial segment of length `m` of the simplicial order: the words of rank less
than `m`. -/
def initialSegment (n m : ℕ) : Set (BinaryWord n) :=
  {x | simplicialRank x < m}

/-- For `n ≥ 1` and `m ≤ 2ⁿ`, the initial segment of length `m` has exactly `m`
elements, and at every radius `r ≥ 0` its closed neighborhood has at most as many
points as the closed neighborhood of any `m`-element subset of the cube. -/
def Statement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ), m ≤ 2 ^ n →
    Nat.card (initialSegment n m) = m ∧
      ∀ (A : Set (BinaryWord n)), Nat.card A = m →
        ∀ (r : ℝ), 0 ≤ r →
          Nat.card (closedNeighborhood (initialSegment n m) r) ≤
            Nat.card (closedNeighborhood A r)

end NumStability.HDP.Contract.HarperInitialSegments
end

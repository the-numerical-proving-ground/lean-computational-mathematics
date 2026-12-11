import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Isoperimetric inequality on the sphere

On the unit sphere of `ℝⁿ`, `n ≥ 1`, with the chord metric and normalized outer area,
every subset `A` has a closed cap `C` of real radius with the same outer area such
that, for every `ε > 0`, the closed `ε`-neighborhood of `C` has area at most that of the
closed `ε`-neighborhood of `A`. The cap does not depend on `ε`, and it is empty when
`A` has outer area zero.
-/

noncomputable section

namespace NumStability.HDP.Contract.SphericalIsoperimetricInequality

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere of `ℝⁿ`, with the chord metric induced by the norm. -/
abbrev Sphere (n : ℕ) :=
  NumStability.HDP.Metric.Sphere.RadiusSphere (Euclidean n) 1

/-- The normalized area on the unit sphere, evaluated on arbitrary sets as an outer
measure. -/
abbrev area (n : ℕ) := NumStability.HDP.Metric.Sphere.unitArea n

/-- The closed cap with center `a` and chord radius `r ∈ ℝ`; it is empty for `r < 0`. -/
def closedCap {n : ℕ} (a : Sphere n) (r : ℝ) : Set (Sphere n) :=
  Metric.closedBall a r

/-- The closed `ε`-neighborhood of a set: the points within distance `ε` of a point of
the set. -/
abbrev neighborhood {n : ℕ} (A : Set (Sphere n)) (epsilon : ℝ) :=
  NumStability.HDP.Metric.closedRadiusNeighborhood A epsilon

/-- Every subset of the unit sphere has a cap of the same outer area whose closed
`ε`-neighborhoods are no larger than those of the subset for all `ε > 0`; the cap is
empty when the area is zero. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Set (Sphere n),
    ∃ (a : Sphere n) (r : ℝ),
      area n (closedCap a r) = area n A ∧
      (area n A = 0 → closedCap a r = ∅) ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        area n (neighborhood (closedCap a r) epsilon) ≤
          area n (neighborhood A epsilon)

end NumStability.HDP.Contract.SphericalIsoperimetricInequality

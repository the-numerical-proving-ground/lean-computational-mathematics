import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Blow-up of half-area sets on the sphere

There is an absolute constant `c > 0` such that for every `n ≥ 1`, every subset `A` of
the sphere of radius `√n` in `ℝⁿ` with normalized area at least `1/2` and every
`t ≥ 0`, the closed `t`-neighborhood of `A` for the chord distance has normalized area
at least `1 - 2 exp(-c t²)`. Areas are outer measures, so `A` need not be measurable;
the measurable case is included. Dimension one and `t = 0` are included.
-/

noncomputable section
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.Sphere

/-- Every subset of the sphere of radius `√n` with at least half of the normalized
area has closed `t`-neighborhoods of area at least `1 - 2 exp(-c t²)`, with one
absolute constant `c`, in every dimension `n ≥ 1` and for every `t ≥ 0`. -/
def sphericalBlowUpStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n),
    ∀ A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)),
      1/2 ≤ (sqrtDimensionArea n hn A).toReal → ∀ t : ℝ, 0 ≤ t →
        1 - 2 * Real.exp (-(c * t^2)) ≤
          (sqrtDimensionArea n hn (NumStability.HDP.Metric.closedRadiusNeighborhood A t)).toReal

end NumStability.HDP.Contract

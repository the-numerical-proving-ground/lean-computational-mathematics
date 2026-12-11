import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Neighborhoods of half-area sets dominate those of a hemisphere

For every `n ≥ 1`, every subset `A` of the sphere of radius `√n` in `ℝⁿ` with normalized
outer area at least `1/2` and every `t ≥ 0`, the closed `t`-neighborhood of `A` for the
chord distance has normalized area at least that of the closed `t`-neighborhood of
the hemisphere `{x | x₁ ≤ 0}`. Areas are outer measures, so `A` need not be
measurable.
-/
noncomputable section
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.Sphere

/-- The closed lower hemisphere `{x | x₁ ≤ 0}` of the sphere of radius `√n` in `ℝⁿ`. -/
def lowerFirstCoordinateHemisphere (n : ℕ) (hn : 0 < n) :
    Set (RadiusSphere (Euclidean n) (Real.sqrt n)) :=
  {x | x.val ⟨0, hn⟩ ≤ 0}

/-- For every `n ≥ 1` and `t ≥ 0`, every subset of normalized outer area at least
`1/2` has a closed `t`-neighborhood at least as large as that of the lower
hemisphere. -/
def hemisphereNeighborhoodComparisonStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n)
    (A : Set (RadiusSphere (Euclidean n) (Real.sqrt n))),
    1 / 2 ≤ (sqrtDimensionArea n hn A).toReal →
      ∀ t : ℝ, 0 ≤ t →
        (sqrtDimensionArea n hn
          (NumStability.HDP.Metric.closedRadiusNeighborhood (lowerFirstCoordinateHemisphere n hn) t)).toReal ≤
        (sqrtDimensionArea n hn
          (NumStability.HDP.Metric.closedRadiusNeighborhood A t)).toReal

end NumStability.HDP.Contract

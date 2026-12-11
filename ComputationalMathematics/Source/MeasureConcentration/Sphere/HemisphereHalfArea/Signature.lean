import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# A hemisphere has half the area of the sphere

On the sphere of radius `√n` in `ℝⁿ`, `n ≥ 1`, with its normalized uniform
probability, the closed hemisphere `{x | x₁ ≤ 0}` has probability exactly `1/2`.
Dimension one, where the sphere has two points, is included.
-/
noncomputable section
namespace NumStability.HDP.Contract.HemisphereHalfArea
open NumStability.HDP.Metric.Sphere

/-- The closed lower hemisphere `{x | x₁ ≤ 0}` of the sphere of radius `√n` in
`ℝⁿ`. -/
def firstHemisphere (n : ℕ) (hn : 0 < n) :
    Set (RadiusSphere (Euclidean n) (Real.sqrt n)) :=
  {x | x.val (⟨0, hn⟩ : Fin n) ≤ 0}

/-- In every dimension `n ≥ 1`, the closed lower hemisphere has normalized area
`1/2`. -/
def hemisphereHalfAreaStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    (sqrtDimensionArea n hn (firstHemisphere n hn)).toReal = (1 / 2 : ℝ)

end NumStability.HDP.Contract.HemisphereHalfArea

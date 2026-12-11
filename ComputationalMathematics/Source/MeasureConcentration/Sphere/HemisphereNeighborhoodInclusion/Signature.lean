import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Caps contained in neighborhoods of a hemisphere

On the sphere of radius `√n` in `ℝⁿ`, `n ≥ 1`, let `H = {x | x₁ ≤ 0}` be the closed
lower hemisphere. For every `t ≥ 0`, the cap `{x | x₁ ≤ τ}` is contained in the
closed `t`-neighborhood of `H` for the chord distance, with threshold `τ = t/√2`
when `n ≥ 2` and `τ = t/2` when `n = 1`. Neighborhood points are within distance
`t` of a point of `H`.
-/

noncomputable section
namespace NumStability.HDP.Contract.HemisphereNeighborhoodInclusion
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere

/-- The closed lower hemisphere `{x | x₁ ≤ 0}` of the sphere of radius `√n` in
`ℝⁿ`. -/
def hemisphere (n : ℕ) (hn : 0 < n) :
    Set (RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))) :=
  {x | x.val (⟨0, hn⟩ : Fin n) ≤ 0}

/-- The cap threshold for neighborhood radius `t`: `t/2` in dimension one and `t/√2`
in every other dimension. -/
def capThreshold (n : ℕ) (t : ℝ) : ℝ :=
  if n = 1 then t / 2 else t / Real.sqrt 2

/-- In every dimension `n ≥ 1` and for every `t ≥ 0`, the cap
`{x | x₁ ≤ capThreshold n t}` lies in the closed `t`-neighborhood of the lower
hemisphere. -/
def hemisphereNeighborhoodInclusionStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (t : ℝ), 0 ≤ t →
    {x : RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) |
      x.val (⟨0, hn⟩ : Fin n) ≤ capThreshold n t} ⊆
      closedRadiusNeighborhood (hemisphere n hn) t

end NumStability.HDP.Contract.HemisphereNeighborhoodInclusion

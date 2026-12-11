import ComputationalMathematics.HDP.Metric.Sphere.RadialScaling
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelCoordinateDistance.Signature

/-!
# Neighborhoods of median sublevel sets on the sphere

Let `μ` be the normalized area on the sphere of radius `√n` in `ℝⁿ`, `n ≥ 1`, and let
`f` be a function whose optimal nonnegative Lipschitz constant for the coordinate
chord distance equals one. If `M` is a median of `f` under `μ`, then for every
`t ≥ 0` the closed `t`-neighborhood `B` of `{f ≤ M}` is Borel measurable, is
contained in `{f ≤ M + t}`, and therefore `μ(B) ≤ μ(f ≤ M + t)`.
-/

noncomputable section
open MeasureTheory
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere

namespace NumStability.HDP.Contract.SphereSublevelEvents

open SphereSublevelCoordinateDistance

/-- On the sphere of radius `√n` with its normalized area: for a function with optimal
Lipschitz constant one and a median `M`, the closed `t`-neighborhood of `{f ≤ M}` is
measurable, lies in `{f ≤ M + t}` and has no larger area, for every `t ≥ 0`. -/
def canonicalEventsStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n)
    (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ),
    (Admissible n f).Nonempty → sInf (Admissible n f) = 1 →
    ∀ M : ℝ,
      let μ := sqrtDimensionArea n hn
      (1 / 2 : ENNReal) ≤ μ {x | f x ≤ M} →
      (1 / 2 : ENNReal) ≤ μ {x | M ≤ f x} →
      ∀ t : ℝ, 0 ≤ t →
        let B := Neighborhood n {x | f x ≤ M} t
        MeasurableSet B ∧ B ⊆ {x | f x ≤ M + t} ∧
          μ B ≤ μ {x | f x ≤ M + t}

end NumStability.HDP.Contract.SphereSublevelEvents

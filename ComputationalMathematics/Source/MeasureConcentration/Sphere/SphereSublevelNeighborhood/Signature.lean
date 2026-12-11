import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Probability.HasLaw

/-!
# Sphere sublevel neighborhoods for the uniform law

Let `X` be a random point with the uniform law `sqrtDimensionArea n hn` on the sphere
of radius `√n` in `ℝⁿ`, `n ≥ 1`, and let `f` have optimal nonnegative Lipschitz
constant one for the chord distance. For every median `M` of `f(X)` and every
`t ≥ 0`, the probability that `X` lies in the closed `t`-neighborhood of `{f ≤ M}` is
at most `P(f(X) ≤ M + t)`. Dimension one is included.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
namespace NumStability.HDP.Contract.SphereSublevelNeighborhood

/-- The neighborhood bound for median sublevel sets, for every uniform random point of
the sphere of radius `√n`, every median and every radius `t ≥ 0`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) μ →
    ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (nonnegativeAdmissible f).Nonempty → sInf (nonnegativeAdmissible f) = 1 →
      ∀ M : ℝ,
        (1 / 2 : ENNReal) ≤ μ {ω | f (X ω) ≤ M} →
        (1 / 2 : ENNReal) ≤ μ {ω | M ≤ f (X ω)} →
        ∀ t : ℝ, 0 ≤ t →
          let A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)) := {x | f x ≤ M}
          μ {ω | X ω ∈ closedRadiusNeighborhood A t} ≤
            μ {ω | f (X ω) ≤ M + t}

end NumStability.HDP.Contract.SphereSublevelNeighborhood

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants

/-!
# Blow-up of median sublevel sets on the sphere

There is an absolute constant `c > 0` such that for every `n ≥ 1`, every random point
`X` with the uniform law on the sphere of radius `√n` in `ℝⁿ`, every function `f` whose
Lipschitz constants `realAdmissible f` form a nonempty set with infimum one, every
median `M` of `f(X)` and every `t ≥ 0`, the probability that `X` lies in the closed
`t`-neighborhood of `{f ≤ M}` for the chord distance is at least `1 - 2 exp(-c t²)`.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
namespace NumStability.HDP.Contract

/-- Blow-up of median sublevel sets of functions with optimal Lipschitz constant one on
the sphere of radius `√n`, for every uniform random point, every median and every
`t ≥ 0`, with one absolute constant. -/
def medianSublevelBlowUpStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
    ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (realAdmissible f).Nonempty → sInf (realAdmissible f) = 1 →
      ∀ M : ℝ,
        ((1 / 2 : ℝ) ≤ P.real {ω | f (X ω) ≤ M} ∧
         (1 / 2 : ℝ) ≤ P.real {ω | M ≤ f (X ω)}) →
        ∀ t : ℝ, 0 ≤ t →
          1 - 2 * Real.exp (-c * t ^ 2) ≤
            P.real {ω | X ω ∈ closedRadiusNeighborhood {x | f x ≤ M} t}

end NumStability.HDP.Contract

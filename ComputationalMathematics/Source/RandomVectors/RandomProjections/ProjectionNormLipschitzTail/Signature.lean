import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lipschitz constant and tail bound for the norm of a projected unit vector

Let `n > 0`, `m ≤ n`, and let `P` be an orthogonal projection of rank `m` on `ℝⁿ`, given as a
matrix. On the unit sphere, viewed as a metric space, let `f(x) = ‖P x‖`. The set of nonnegative
Lipschitz constants of `f` is nonempty and its infimum is at most one. There is an absolute
constant `c > 0` such that for every random point `X` of the unit sphere with the normalized
surface measure as its law, on any probability space, and every `t ≥ 0`, the probability that
`|f(X) - √(m/n)| ≥ t` is at most `2 exp(-c n t²)`. Ranks `0` and `n` are included; the projection
is fixed and only the point of the sphere is random.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
namespace NumStability.HDP.Contract.ProjectionNormLipschitzTail

/-- For every orthogonal projection `P`, the optimal Lipschitz constant of `x ↦ ‖P x‖` on the
unit sphere is at most one, and the deviation of `‖P X‖` from `√(m/n)` for a uniform random
point `X` of the sphere has a Gaussian tail with an absolute constant. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n →
    ∀ (m : ℕ), m ≤ n →
    ∀ P : NumStability.HDP.ProjectorMatrixGrassmannian.RealMatrix n,
      NumStability.HDP.ProjectorMatrixGrassmannian.IsProjector n m P →
      let f : RadiusSphere (Euclidean n) 1 → ℝ := fun x =>
        ‖NumStability.HDP.ProjectorMatrixGrassmannian.projectedVector n P x.val‖
      ((nonnegativeAdmissible f).Nonempty ∧
        sInf (nonnegativeAdmissible f) ≤ 1) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) μ →
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |f (X ω) - Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
            2 * Real.exp (-c * (n : ℝ) * t^2)

end NumStability.HDP.Contract.ProjectionNormLipschitzTail

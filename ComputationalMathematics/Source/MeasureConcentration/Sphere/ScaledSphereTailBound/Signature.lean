import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Probability.HasLaw

/-!
# Tail bound on the sphere of radius √n in two metrics

There is an absolute constant `c > 0` such that the following holds for every
`n ≥ 1` and every random point `X` with the uniform law (the normalized area) on the
sphere of radius `√n` in `ℝⁿ`. Let `f` be Lipschitz either for the chord distance or,
when `n ≥ 2`, for the angular distance `√n · ∠(x, y)`, which is the shortest-arc
distance, and let `L` be the infimum of its nonnegative Lipschitz constants in that
metric. Then `f(X)` is integrable. If `L > 0`, then
`P(|f(X) - E f(X)| ≥ t) ≤ 2 exp(-c t² / L²)` for all `t ≥ 0`. If `L = 0`, the event
`|f(X) - E f(X)| ≥ 0` has probability one and `|f(X) - E f(X)| ≥ t` has probability
zero for every `t > 0`. The angular distance is not used for `n = 1`, where the sphere
has two points. No concentration hypothesis is assumed.
-/

noncomputable section
universe u
namespace NumStability.HDP.Contract.ScaledSphereTailBound
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

/-- The angular distance `√n · ∠(x, y)` on the sphere of radius `√n`: the radius times
the central angle. It is used only for `n ≥ 2`. -/
def angularDistance {n : ℕ}
    (x y : RadiusSphere (Euclidean n) (Real.sqrt n)) : ℝ :=
  Real.sqrt n * InnerProductGeometry.angle x.val y.val

/-- The nonnegative Lipschitz constants of `f` for the angular distance. -/
def nonnegativeAngularAdmissible {n : ℕ}
    (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * angularDistance x y}

/-- The tail conclusion for a random variable `Y` with scale `L` and constant `c`: `Y`
is integrable; if `L > 0`, then `P(|Y - E Y| ≥ t) ≤ 2 exp(-c t² / L²)` for all `t ≥ 0`;
if `L = 0`, then `|Y - E Y| ≥ 0` has probability one and `|Y - E Y| ≥ t` has
probability zero for every `t > 0`. -/
def TailCertificate {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (L c : ℝ) : Prop :=
  Integrable Y P ∧
    (0 < L → ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |Y ω - ∫ z, Y z ∂P|} ≤
        2 * Real.exp (-(c * t ^ 2) / L ^ 2)) ∧
    (L = 0 → P.real {ω | 0 ≤ |Y ω - ∫ z, Y z ∂P|} = 1 ∧
      ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |Y ω - ∫ z, Y z ∂P|} = 0)

/-- One constant `c > 0` such that, for every `n ≥ 1` and every uniform random point
of the sphere of radius `√n`, every chord-Lipschitz function and, when `n ≥ 2`, every
angle-Lipschitz function satisfies `TailCertificate` with its optimal nonnegative
Lipschitz constant. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
      (∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
        (nonnegativeAdmissible f).Nonempty →
          TailCertificate P (fun ω => f (X ω))
            (sInf (nonnegativeAdmissible f)) c) ∧
      (2 ≤ n → ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
        (nonnegativeAngularAdmissible f).Nonempty →
          TailCertificate P (fun ω => f (X ω))
            (sInf (nonnegativeAngularAdmissible f)) c)

end NumStability.HDP.Contract.ScaledSphereTailBound

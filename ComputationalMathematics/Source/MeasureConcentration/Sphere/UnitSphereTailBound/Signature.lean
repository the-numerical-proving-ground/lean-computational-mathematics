import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Probability.HasLaw

/-!
# Tail bound on the unit sphere in two metrics

There is an absolute constant `c > 0` such that for every random point `X` with the
uniform law on the unit sphere of `ℝⁿ` and every function `f`, with `L` the infimum of
the nonnegative Lipschitz constants of `f` for the chord distance (`n ≥ 1`) or for the
angular distance (`n ≥ 2`): `f(X)` is integrable; if `L > 0`, then
`P(|f(X) - E f(X)| ≥ t) ≤ 2 exp(-c n t² / L²)` for all `t ≥ 0`; if `L = 0`, the event
`|f(X) - E f(X)| ≥ 0` has probability one and `|f(X) - E f(X)| ≥ t` has probability
zero for every `t > 0`. No concentration hypothesis is assumed.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

namespace NumStability.HDP.Contract.UnitSphereTailBound


/-- The central angle `∠(x, y)` between points of the unit sphere, used only for
`n ≥ 2`. -/
def angularDistance {n : ℕ}
    (x y : RadiusSphere (Euclidean n) 1) : ℝ :=
  InnerProductGeometry.angle x.val y.val

/-- The nonnegative Lipschitz constants of `f` for the angular distance. -/
def nonnegativeAngularAdmissible {n : ℕ}
    (f : RadiusSphere (Euclidean n) 1 → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * angularDistance x y}

/-- The tail conclusion for `Y` with scale `L`, dimension `n` and constant `c`: `Y` is
integrable; if `L > 0`, then `P(|Y - E Y| ≥ t) ≤ 2 exp(-c n t² / L²)` for all `t ≥ 0`;
if `L = 0`, then `|Y - E Y| ≥ 0` has probability one and `|Y - E Y| ≥ t` has
probability zero for every `t > 0`. -/
def TailCertificate {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (n : ℕ) (L c : ℝ) : Prop :=
  Integrable Y P ∧
    (0 < L → ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |Y ω - ∫ z, Y z ∂P|} ≤
        2 * Real.exp (-(c * (n : ℝ) * t ^ 2) / L ^ 2)) ∧
    (L = 0 → P.real {ω | 0 ≤ |Y ω - ∫ z, Y z ∂P|} = 1 ∧
      ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |Y ω - ∫ z, Y z ∂P|} = 0)

/-- One constant `c > 0` such that every chord-Lipschitz function (`n ≥ 1`) and every
angle-Lipschitz function (`n ≥ 2`) of a uniform point of the unit sphere satisfies
`TailCertificate` with its optimal nonnegative Lipschitz constant. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) P →
        ∀ f : RadiusSphere (Euclidean n) 1 → ℝ,
          (nonnegativeAdmissible f).Nonempty →
          TailCertificate P (fun ω => f (X ω)) n
            (sInf (nonnegativeAdmissible f)) c) ∧
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) P →
        ∀ f : RadiusSphere (Euclidean n) 1 → ℝ,
          (nonnegativeAngularAdmissible f).Nonempty →
          TailCertificate P (fun ω => f (X ω)) n
            (sInf (nonnegativeAngularAdmissible f)) c)

end NumStability.HDP.Contract.UnitSphereTailBound

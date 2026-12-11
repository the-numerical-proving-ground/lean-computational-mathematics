import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Probability.HasLaw
import ComputationalMathematics.HDP.Metric.Sphere.Geodesic
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concentration on the unit sphere in two metrics

There is an absolute constant `C > 0` such that for every random point `X` with the
uniform law on the unit sphere of `ℝⁿ` and every function `f` on the sphere, with
`Y = f(X)`: if `n ≥ 1` and `f` is Lipschitz for the chord distance, then `Y` is
integrable and `‖Y - E Y‖_ψ₂ ≤ C L / √n`; if `n ≥ 2` and `f` is Lipschitz for the
angular (shortest-arc) distance, the same bound holds. In each case `L` is the
infimum of the nonnegative Lipschitz constants of `f` in the given metric.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
namespace NumStability.HDP.Contract.UnitSphereConcentration

/-- Centered ψ₂ concentration on the unit sphere with rate `L / √n`, for the chord
distance when `n ≥ 1` and for the angular distance when `n ≥ 2`, with one constant. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) μ →
        ∀ f : RadiusSphere (Euclidean n) 1 → ℝ,
          (nonnegativeAdmissible f).Nonempty →
          let Y : Ω → ℝ := fun ω => f (X ω)
          Integrable Y μ ∧
          PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
            ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)) ∧
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) μ →
        ∀ f : RadiusSphere (Euclidean n) 1 → ℝ,
          let S : Set ℝ := {L | 0 ≤ L ∧ ∀ x y,
            dist (f x) (f y) ≤ L * Geodesic.angularDistance 1 x y}
          S.Nonempty →
          let Y : Ω → ℝ := fun ω => f (X ω)
          Integrable Y μ ∧
          PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
            ENNReal.ofReal (C * sInf S / Real.sqrt n))

end NumStability.HDP.Contract.UnitSphereConcentration

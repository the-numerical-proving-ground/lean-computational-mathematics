import ComputationalMathematics.HDP.Metric.Sphere.Geodesic
import ComputationalMathematics.HDP.Metric.Concentration

/-!
# Concentration on the sphere for the chord and angular distances

There is an absolute constant `C > 0` such that for every `n ≥ 1` and every random
point `X` with the uniform law on the sphere of radius `√n` in `ℝⁿ`, every function `f`
that is Lipschitz for the chord distance satisfies `‖f(X) - E f(X)‖_ψ₂ ≤ C L`, where
`L` is the infimum of its Lipschitz constants, and the same holds for functions that
are Lipschitz for the angular distance `√n · ∠(x, y)`, with their angular Lipschitz
constants. For `n ≥ 2` the angular distance is the shortest-arc distance; dimension
one, where the sphere has two points, is included for both distances.
-/

noncomputable section
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geodesic
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian

/-- Centered ψ₂ concentration for functions of a uniform point of the sphere of radius
`√n`, with one constant for the chord and the angular distance and the infimum of the
Lipschitz constants in each metric, in every dimension `n ≥ 1`. -/
def sphericalConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
      (∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
        (realLipschitzConstants f).Nonempty →
          Integrable (fun ω => f (X ω)) P ∧
          PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
            ENNReal.ofReal (C * sInf (realLipschitzConstants f))) ∧
      (∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
        (angularLipschitzConstants f).Nonempty →
          Integrable (fun ω => f (X ω)) P ∧
          PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
            ENNReal.ofReal (C * sInf (angularLipschitzConstants f)))

end NumStability.HDP.Contract

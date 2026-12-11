import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Probability.HasLaw

/-!
# Concentration on `SO(n)` in square-exponential form

There is one absolute constant `C > 0` such that for every `n ≥ 1`, every random matrix `X`
with the Haar law of `SO(n)` and every function `f` with a nonnegative Lipschitz constant for
the Frobenius metric, `f(X)` is integrable and, with `Z = f(X) - E f(X)` and
`b = C ‖f‖_Lip / √n`, `Z` is measurable, `Z = 0` almost surely if `b = 0`, and
`E exp(Z²/b²) ≤ 2` if `b > 0`. This is the `ψ₂` concentration bound on `SO(n)` with the
conclusion written as a square-exponential moment bound, the Lipschitz constants taken from
the metric space structure, and the law given by `HasLaw`.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.SpecialOrthogonalSquareExponentialBound

open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.Metric.LipschitzConstants

/-- The Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- Square-exponential concentration on `SO(n)` for every random matrix with the Haar law, on
every probability space, with an explicit clause for scale zero. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → SpecialOrthogonal n), Measurable X →
      HasLaw X (probabilityHaar n) P →
      ∀ f : SpecialOrthogonal n → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        let Z : Ω → ℝ := fun ω => Y ω - ∫ z, Y z ∂P
        let b : ℝ := C * sInf (nonnegativeAdmissible f) / Real.sqrt n
        Integrable Y P ∧ Measurable Z ∧
          (b = 0 → Z =ᵐ[P] (fun _ => 0)) ∧
          (0 < b →
            Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
            (∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P) ≤ 2)

end NumStability.HDP.Contract.SpecialOrthogonalSquareExponentialBound

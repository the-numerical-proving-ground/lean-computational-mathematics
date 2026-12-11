import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Probability.HasLaw
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Median concentration on the sphere

There are absolute constants `c, C_med, C_mean > 0` such that the following holds for
every `n ≥ 1`, every random point `X` with the uniform law on the sphere of radius `√n`
in `ℝⁿ` and every Lipschitz function `f` on that sphere, with `Y = f(X)`. The variable
`Y` is integrable and `‖Y - E Y‖_ψ₂ ≤ C_mean L`, where `L` is the optimal nonnegative
Lipschitz constant, possibly zero. If `L = 1` and `M` is any median of `Y`, then for
all `t ≥ 0`
`P(Y ≤ M + t) ≥ 1 - 2 exp(-c t²)`, `P(Y ≥ M - t) ≥ 1 - 2 exp(-c t²)` and
`P(|Y - M| ≤ t) ≥ 1 - 4 exp(-c t²)`, and moreover `‖Y - M‖_ψ₂ ≤ C_med`. Medians are
not assumed to be unique.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
namespace NumStability.HDP.Contract.SphereMedianConcentration

/-- The mean-centered ψ₂ bound for Lipschitz functions on the sphere of radius `√n`,
and for functions with optimal Lipschitz constant one the one- and two-sided
deviation bounds around every median and the ψ₂ bound of `Y - M`, with absolute
constants. -/
def Statement : Prop :=
  ∃ c Cmed Cmean : ℝ, 0 < c ∧ 0 < Cmed ∧ 0 < Cmean ∧
    ∀ (n : ℕ) (hn : 0 < n)
      (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
      Measurable X → HasLaw X (sqrtDimensionArea n hn) μ →
      ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
        (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        Integrable Y μ ∧
        PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
          ENNReal.ofReal (Cmean * sInf (nonnegativeAdmissible f)) ∧
        (sInf (nonnegativeAdmissible f) = 1 →
          ∀ M : ℝ,
            (1 / 2 : ENNReal) ≤ μ {ω | Y ω ≤ M} →
            (1 / 2 : ENNReal) ≤ μ {ω | M ≤ Y ω} →
            (∀ t : ℝ, 0 ≤ t →
              1 - 2 * Real.exp (-(c * t ^ 2)) ≤ μ.real {ω | Y ω ≤ M + t} ∧
              1 - 2 * Real.exp (-(c * t ^ 2)) ≤ μ.real {ω | M - t ≤ Y ω} ∧
              1 - 4 * Real.exp (-(c * t ^ 2)) ≤ μ.real {ω | |Y ω - M| ≤ t}) ∧
            PsiTwoNorm μ (fun ω => Y ω - M) ≤ ENNReal.ofReal Cmed)

end NumStability.HDP.Contract.SphereMedianConcentration

import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import ComputationalMathematics.Geometry.Manifold.FiniteModelUnitTangentCompactness
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.HasLaw

/-!
# Concentration on manifolds with positive Ricci curvature, `ψ₂` form

There is one absolute constant `C > 0` such that, for every compact connected smooth
Riemannian manifold `(M, g)` without boundary modelled on `ℝⁿ` (any `n`), whose Ricci lower
constant `c(M)` is positive, every random point `X` whose law is the normalized Riemannian
volume and every function `f` Lipschitz for the Riemannian distance: `f(X)` is integrable,
`f(X) - E f(X)` is sub-Gaussian, and `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √c(M)`. Here the
distance and the normalized volume are constructed from `g`, `c(M)` is the infimum of the
Ricci curvature over unit tangent vectors in positive dimension and `0` in dimension zero
(`completedRicciLowerConstant`), and `‖f‖_Lip` is the optimal nonnegative Lipschitz constant.
Integrability and sub-Gaussianity are conclusions.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.HDP.Contract.RicciCurvaturePsiTwoConcentration

open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Manifold.RiemannianVolumeGluing
open NumStability.Geometry.Manifold.FiniteModelUnitTangentCompactness
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- `ψ₂` concentration with one constant `C` on every compact connected Riemannian manifold
with positive Ricci lower constant, for every measurable random point with the normalized
volume law and every Lipschitz function. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [Nonempty M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
      ∀ g : ContMDiffRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (EuclideanSpace ℝ (Fin n))
        (fun p : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p),
      let e := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
      0 < completedRicciLowerConstant g →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Ω → M), Measurable X → HasLaw X (normalizedChartVolume g e) P →
          ∀ f : M → ℝ,
            (letI : MetricSpace M := canonicalMetricSpace g;
              (nonnegativeAdmissible f).Nonempty) →
            letI : MetricSpace M := canonicalMetricSpace g
            let Y : Ω → ℝ := fun o => f (X o)
            Integrable Y P ∧
              IsSubGaussian P (fun o => Y o - ∫ a, Y a ∂P) ∧
              PsiTwoNorm P (fun o => Y o - ∫ a, Y a ∂P) ≤
                ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) /
                  Real.sqrt (completedRicciLowerConstant g))

end NumStability.HDP.Contract.RicciCurvaturePsiTwoConcentration

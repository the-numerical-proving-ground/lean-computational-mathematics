import ComputationalMathematics.HDP.Geometry.Grassmannian.Characterizations
import ComputationalMathematics.Analysis.OperatorNorms.ContinuousLinearMapMetric
import ComputationalMathematics.Analysis.FiniteDimensional.Basis
import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.HasLaw

/-!
# Concentration on the Grassmannian of subspaces

The Grassmannian `G(n,m)` of `m`-dimensional subspaces of `ℝⁿ` carries the metric given by
the operator norm of the difference of orthogonal projections, and its canonical law, which
is invariant under the orthogonal group. There is one absolute constant `C > 0` such that
for every `n ≥ 1`, every `m ≤ n` (including `m = 0` and `m = n`, where `G(n,m)` is a point),
every random subspace `X` with the canonical law and every Lipschitz `f : G(n,m) → ℝ`, `f(X)`
is integrable and `f(X) - E f(X)` is sub-Gaussian with
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √n`, where `‖f‖_Lip` is the optimal nonnegative
Lipschitz constant (possibly zero). Nothing about concentration on `SO(n)` or Ricci
curvature is assumed. This is the formulation in terms of subspaces; the same bound in
projection-matrix coordinates is equivalent to it.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.GrassmannianSubspaceConcentration
open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
/-- The projection metric on the Grassmannian. -/
local instance (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  ProjectionMetric.grassmannMetric n m
/-- The Borel σ-algebra of the projection metric on the Grassmannian. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- Concentration on `G(n,m)` for all ranks and all random subspaces with the canonical law,
with one absolute constant and the optimal Lipschitz constant; functions with Lipschitz
constant zero and the one-point endpoint ranks are included. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Grassmannian n m), Measurable X →
      HasLaw X (CanonicalLaw.intrinsicLaw n m hmn) P →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        Integrable Y P ∧
        IsSubGaussian P (fun ω => Y ω - ∫ z, Y z ∂P) ∧
        PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)
end NumStability.HDP.Contract.GrassmannianSubspaceConcentration

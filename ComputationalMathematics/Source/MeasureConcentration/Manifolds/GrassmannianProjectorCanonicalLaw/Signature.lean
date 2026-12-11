import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Action
import ComputationalMathematics.Analysis.InnerProductSpace.RealInstanceCoherence
import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# Concentration on the Grassmannian in projector coordinates, with the law as a conclusion

In projection-matrix coordinates: there is one absolute constant `C > 0` such that for every
`n ≥ 1`, every `k ≤ n` and every random rank-`k` subspace `X` that is invariant in
distribution under conjugation by orthogonal matrices, `X` has the canonical law, and for
every Lipschitz function `f` (operator-norm distance), `f(X)` is integrable and
`f(X) - E f(X)` is sub-Gaussian with `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √n`. This differs
from `GrassmannianProjectorConcentration.Statement` only by the additional conclusion that the
law is canonical.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.GrassmannianProjectorCanonicalLaw
open NumStability.HDP.Geometry.Grassmannian.Coordinates

/-- One constant `C > 0` for every dimension, rank, invariant random subspace and Lipschitz
function: the random subspace has the canonical law, and the function of it is integrable
and satisfies the centered sub-Gaussian bound at scale `C ‖f‖_Lip / √n`. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, (hk : k ≤ n) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Grassmannian n k), Measurable X → Invariant n k μ X →
      HasLaw X (Canonical.law n k hk) μ ∧
      ∀ f : Grassmannian n k → ℝ, (Admissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        let M := NumStability.LebesgueExpectation.expectation μ Y
        Integrable Y μ ∧
        NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ (fun ω => Y ω - M) ∧
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ (fun ω => Y ω - M) ≤
          ENNReal.ofReal (C * sInf (Admissible f) / Real.sqrt n)
end NumStability.HDP.Contract.GrassmannianProjectorCanonicalLaw

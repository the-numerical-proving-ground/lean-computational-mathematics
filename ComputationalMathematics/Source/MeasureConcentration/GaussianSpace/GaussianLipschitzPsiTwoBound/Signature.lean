import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# The `ψ₂` bound for Lipschitz functions of a Gaussian vector

There is one absolute constant `C > 0` such that, for every dimension `n` (including `n = 0`),
every random vector `X` in `ℝⁿ` with the standard Gaussian law and every Lipschitz function
`f : ℝⁿ → ℝ`, the variable `f(X)` is integrable and `f(X) - E f(X)` is sub-Gaussian with
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip`, where `‖f‖_Lip` is the optimal nonnegative Lipschitz
constant (possibly zero). This is the same proposition as Gaussian concentration,
`GaussianConcentration.gaussianConcentrationStatement`.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.GaussianLipschitzPsiTwoBound
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The optimal Lipschitz constant: the infimum of the nonnegative Lipschitz constants. -/
def optimalLipschitzNorm {n : ℕ} (f : Euclidean n → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible f)

/-- The `ψ₂` bound with one constant `C > 0` for all dimensions, every random vector with the
standard Gaussian law and every function with a nonnegative Lipschitz constant, at the
optimal Lipschitz constant. -/
def gaussianLipschitzPsiTwoBoundStatement : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Euclidean n),
    Measurable X → HasLaw X (NumStability.standardGaussianEuclideanMeasure n) P →
    ∀ f : Euclidean n → ℝ, (nonnegativeAdmissible f).Nonempty →
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y P ∧
      IsSubGaussian P (fun ω => Y ω-∫ z, Y z ∂P) ∧
      PsiTwoNorm P (fun ω => Y ω-∫ z, Y z ∂P) ≤
        ENNReal.ofReal (C*optimalLipschitzNorm f)

end NumStability.HDP.Contract.GaussianLipschitzPsiTwoBound

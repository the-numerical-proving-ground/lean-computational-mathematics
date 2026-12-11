import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# Gaussian concentration

There is one absolute constant `C > 0` such that, for every dimension `n` (including `n = 0`),
every random vector `X` in `ℝⁿ` with the standard Gaussian law and every Lipschitz function
`f : ℝⁿ → ℝ`, the variable `f(X)` is integrable, `f(X) - E f(X)` is sub-Gaussian, and
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip`. Here `‖f‖_Lip` is the optimal nonnegative Lipschitz
constant of `f`, which may be zero; integrability and sub-Gaussianity are conclusions.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.GaussianConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The optimal Lipschitz constant: the infimum of the nonnegative Lipschitz constants. -/
def optimalLipschitzNorm {n : ℕ} (f : Euclidean n → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible f)

/-- Gaussian concentration: one constant `C > 0` for all dimensions, every random vector with
the standard Gaussian law and every function with a nonnegative Lipschitz constant, with the
optimal Lipschitz constant on the right-hand side. -/
def gaussianConcentrationStatement : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Euclidean n),
    Measurable X → HasLaw X (NumStability.standardGaussianEuclideanMeasure n) P →
    ∀ f : Euclidean n → ℝ, (nonnegativeAdmissible f).Nonempty →
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y P ∧
      IsSubGaussian P (fun ω => Y ω-∫ z, Y z ∂P) ∧
      PsiTwoNorm P (fun ω => Y ω-∫ z, Y z ∂P) ≤
        ENNReal.ofReal (C*optimalLipschitzNorm f)

end NumStability.HDP.Contract.GaussianConcentration

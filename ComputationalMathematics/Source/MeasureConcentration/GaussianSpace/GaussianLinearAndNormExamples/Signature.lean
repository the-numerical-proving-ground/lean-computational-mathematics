import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Metric.Lipschitz.Linear
import ComputationalMathematics.HDP.Scalar.SubGaussian
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Gaussian concentration for linear functionals and the Euclidean norm

There is one absolute constant `C > 0` such that, for every dimension `n` and every random
vector `X` in `ℝⁿ` with independent standard normal coordinates:
* for every linear functional `f` (including `f = 0`), `f(X)` is integrable with mean zero,
  the optimal Lipschitz constant of `f` equals its operator norm `‖f‖`, and
  `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖`;
* `‖X‖` is integrable, the optimal Lipschitz constant of the Euclidean norm is `1` for
  `n ≥ 1` and `0` for `n = 0`, and `‖ ‖X‖ - E ‖X‖ ‖_{ψ₂}` is at most `C` times that constant.

Lipschitz constants are the optimal nonnegative ones.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The optimal Lipschitz constant of a function on `ℝⁿ`: the infimum of its nonnegative
Lipschitz constants. -/
def gaussianSpecialCasesLipschitzNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible f)

/-- The random vector of `ℝⁿ` with coordinates `X i ω`. -/
def gaussianSpecialCasesVector {n : ℕ} {Ω : Type u}
    (X : Fin n → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => X i ω)

/-- Concentration of linear functionals and of the Euclidean norm of a standard Gaussian
vector, with one constant for all dimensions. Integrability and the values of the optimal
Lipschitz constants are conclusions; in dimension zero the norm has optimal Lipschitz
constant `0`. -/
def gaussianLinearAndNormExamplesStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    NumStability.HDP.Vector.Gaussian.IsStandardNormal P X →
    (∀ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
      let Y : Ω → ℝ := fun ω => f (gaussianSpecialCasesVector X ω)
      let L : ℝ := gaussianSpecialCasesLipschitzNorm (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (nonnegativeAdmissible (f : EuclideanSpace ℝ (Fin n) → ℝ)).Nonempty ∧
      Integrable Y P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      L = ‖f.toContinuousLinearMap‖ ∧
      PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤ ENNReal.ofReal (C * L)) ∧
    (let Y : Ω → ℝ := fun ω => ‖gaussianSpecialCasesVector X ω‖
     let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖x‖
     let L : ℝ := gaussianSpecialCasesLipschitzNorm f
     (nonnegativeAdmissible f).Nonempty ∧ Integrable Y P ∧
       L = (if n = 0 then 0 else 1) ∧
       PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤ ENNReal.ofReal (C * L))

end NumStability.HDP.Contract

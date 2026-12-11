import ComputationalMathematics.HDP.Metric.Hessian
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Concentration for measures with strongly convex potentials

There is one absolute constant `C > 0` such that for every dimension `n`, every potential
`U : ℝⁿ → ℝ` that is differentiable near every point and whose derivative is differentiable
everywhere (no continuity of the second derivative is assumed), every `κ > 0` with
`Hess U(x) - κ I` positive semidefinite for all `x`, every random vector `X` whose law is the
measure `e^{-U(x)} dx`, and every function `f : ℝⁿ → ℝ` Lipschitz for the Euclidean distance:
`f(X)` is integrable, `f(X) - E f(X)` is sub-Gaussian, and
`‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √κ`, where `‖f‖_Lip` is the optimal nonnegative Lipschitz
constant.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace NumStability.HDP.Contract.StronglyConvexPotentialConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The measure with density `e^{-U}` with respect to Lebesgue measure. -/
def potentialMeasure {n : ℕ} (U : Euclidean n → ℝ) : Measure (Euclidean n) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))

/-- The Hessian matrix of `U` at `x` in the standard basis. -/
def hessian {n : ℕ} (U : Euclidean n → ℝ) (x : Euclidean n) :
    Matrix (Fin n) (Fin n) ℝ :=
  NumStability.HDP.Metric.Hessian.secondDerivativeMatrix U x
    (fun i => EuclideanSpace.single i 1)

/-- The optimal Lipschitz constant: the infimum of the nonnegative Lipschitz constants. -/
def optimalLipschitzNorm {n : ℕ} (f : Euclidean n → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible f)

/-- Concentration with one absolute constant for every measure `e^{-U} dx` whose potential has
Hessian at least `κ I`, at scale `C ‖f‖_Lip / √κ`. Integrability and sub-Gaussianity are
conclusions. -/
def stronglyConvexPotentialConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Euclidean n)
    (U : Euclidean n → ℝ) (κ : ℝ),
    Measurable X → HasLaw X (potentialMeasure U) P →
    (∀ x : Euclidean n,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y) ∧
        DifferentiableAt ℝ (fderiv ℝ U) x) →
    0 < κ →
    (∀ x : Euclidean n, Matrix.PosSemidef (hessian U x - κ • (1 : Matrix (Fin n) (Fin n) ℝ))) →
    ∀ f : Euclidean n → ℝ, (nonnegativeAdmissible f).Nonempty →
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y P ∧
      IsSubGaussian P (fun ω => Y ω - ∫ z, Y z ∂P) ∧
      PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
        ENNReal.ofReal (C * optimalLipschitzNorm f / Real.sqrt κ)

end NumStability.HDP.Contract.StronglyConvexPotentialConcentration

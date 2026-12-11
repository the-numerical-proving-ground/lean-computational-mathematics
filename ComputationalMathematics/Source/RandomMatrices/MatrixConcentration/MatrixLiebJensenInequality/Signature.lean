import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Jensen's inequality for the Lieb trace function

Fix a real symmetric `n × n` matrix `H`. A function `φ` on matrices realizes the Lieb trace
function `A ↦ tr exp(H + log A)` (`LiebTraceRealization`) if, for every positive definite `A`,
a spectral logarithm `L` of `A` and a spectral exponential `E` of `H + L` exist with
`φ A = tr E`, and `φ A = tr E` for every such pair; values of `φ` at other matrices are
unconstrained. The statement asserts that such a `φ` exists and that, for every such `φ` and
every measurable, integrable random matrix `X` that is almost surely positive definite, the mean
`𝔼 X` is positive definite, `φ(X)` is integrable, and `𝔼 φ(X) ≤ φ(𝔼 X)`.

No concavity of `φ` is assumed; the inequality is a property of this particular function.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.Elementwise

/-- `φ` agrees with `A ↦ tr exp(H + log A)` on positive definite matrices `A`, for every choice
of the spectral logarithm and exponential, and such a choice exists. Values of `φ` at other
matrices are unconstrained. -/
def LiebTraceRealization {n : ℕ} (H : RealMatrix n)
    (φ : RealMatrix n → ℝ) : Prop :=
  ∀ A : RealMatrix n, RawPSD A → IsUnit A →
    (∃ L E : RealMatrix n,
      RawSpectralImage A Real.log L ∧
      RawSpectralImage (H + L) Real.exp E ∧ φ A = Matrix.trace E) ∧
    (∀ L E : RealMatrix n,
      RawSpectralImage A Real.log L →
      RawSpectralImage (H + L) Real.exp E → φ A = Matrix.trace E)

/-- Jensen's inequality `𝔼 φ(X) ≤ φ(𝔼 X)` for every realization `φ` of the Lieb trace function
and every integrable, almost surely positive definite random matrix `X`. -/
def matrixLiebJensenStatement : Prop :=
  ∀ (n : ℕ) (H : RealMatrix n), RawSymmetric H →
    (∃ φ : RealMatrix n → ℝ, LiebTraceRealization H φ) ∧
    (∀ φ : RealMatrix n → ℝ, LiebTraceRealization H φ →
      letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
      letI : MeasurableSpace (RealMatrix n) := borel _
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → RealMatrix n),
        Measurable X →
        (∀ᵐ ω ∂μ, RawPSD (X ω) ∧ IsUnit (X ω)) →
        Integrable X μ →
          let M : RealMatrix n := ∫ ω, X ω ∂μ
          (RawPSD M ∧ IsUnit M) ∧
            Integrable (fun ω => φ (X ω)) μ ∧
            (∫ ω, φ (X ω) ∂μ) ≤ φ M)

end NumStability.HDP.Contract

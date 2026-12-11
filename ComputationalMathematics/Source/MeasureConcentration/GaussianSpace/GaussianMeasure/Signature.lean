import ComputationalMathematics.HDP.Vector.Gaussian
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The standard Gaussian measure and its density

For every dimension `n`, the standard Gaussian measure `γₙ` on `ℝⁿ` is a probability measure
with density `(2π)^{-n/2} e^{-‖x‖²/2}` with respect to Lebesgue measure, and the kernel
`e^{-‖x‖²/2}` is integrable. For every random vector `X` with law `γₙ` and every Borel set
`A`, `P(X ∈ A) = γₙ(A) = (2π)^{-n/2} ∫_A e^{-‖x‖²/2} dx`. In dimension zero `γ₀` is the unit
point mass and the density is `1`. Only Borel sets are considered.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GaussianMeasure

/-- Euclidean space `ℝⁿ`. -/
abbrev gaussianMeasureDefinitionEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalizing factor `(2π)^{-n/2}`. -/
def gaussianMeasureNormalizingFactor (n : ℕ) : ℝ :=
  Real.rpow (2 * Real.pi) (-(n : ℝ) / 2)

/-- The Gaussian kernel `e^{-‖x‖²/2}`. -/
def gaussianMeasureKernel (n : ℕ) (x : gaussianMeasureDefinitionEuclidean n) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2)

/-- The standard Gaussian density `(2π)^{-n/2} e^{-‖x‖²/2}`. -/
def gaussianMeasureDensity (n : ℕ) (x : gaussianMeasureDefinitionEuclidean n) : ℝ :=
  gaussianMeasureNormalizingFactor n * gaussianMeasureKernel n x

/-- The standard Gaussian measure is a probability measure with the standard Gaussian
density, its kernel is integrable, and every random vector with this law gives each Borel set
the probability `(2π)^{-n/2} ∫_A e^{-‖x‖²/2} dx`. -/
def gaussianMeasureBorelDensityStatement : Prop :=
  ∀ n : ℕ,
    let gamma : Measure (gaussianMeasureDefinitionEuclidean n) := NumStability.standardGaussianEuclideanMeasure n
    IsProbabilityMeasure gamma ∧
    Integrable (gaussianMeasureKernel n) (volume : Measure (gaussianMeasureDefinitionEuclidean n)) ∧
    gamma = (volume : Measure (gaussianMeasureDefinitionEuclidean n)).withDensity
      (fun x => ENNReal.ofReal (gaussianMeasureDensity n x)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → gaussianMeasureDefinitionEuclidean n), Measurable X → HasLaw X gamma P →
      ∀ A : Set (gaussianMeasureDefinitionEuclidean n), MeasurableSet A →
        P.real (X ⁻¹' A) = gamma.real A ∧
        gamma.real A = gaussianMeasureNormalizingFactor n *
          ∫ x in A, gaussianMeasureKernel n x ∂(volume : Measure (gaussianMeasureDefinitionEuclidean n))

end NumStability.HDP.Contract.GaussianMeasure

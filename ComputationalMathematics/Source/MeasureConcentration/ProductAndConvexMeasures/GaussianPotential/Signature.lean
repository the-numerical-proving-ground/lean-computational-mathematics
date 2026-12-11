import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Gaussian measure as a measure with a potential

On `ℝⁿ` (any `n`, including `n = 0`) let `V(x) = ‖x‖²/2 + (n/2) log(2π)`. The standard
Gaussian density is positive and equals `e^{-V}`; `e^{-V}` is integrable with integral `1`;
and the standard Gaussian measure `γₙ` is the probability measure with density `e^{-V}` with
respect to Lebesgue measure. For every random vector `X` with law `γₙ`, the probability of
each Borel event `X ∈ A` is `∫_A e^{-V}`, and Gaussian concentration holds: there is one
absolute constant `C > 0` such that for every Lipschitz `g`, `g(X)` is integrable,
`g(X) - E g(X)` is sub-Gaussian, and `‖g(X) - E g(X)‖_{ψ₂} ≤ C ‖g‖_Lip`, with `‖g‖_Lip` the
optimal nonnegative Lipschitz constant. Nothing about concentration or curvature is assumed.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumStability.HDP.Contract.GaussianPotential
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The additive constant `(n/2) log(2π)` of the Gaussian potential. -/
def normalizingConstant (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) * Real.log (2 * Real.pi)

/-- The standard Gaussian potential `V(x) = ‖x‖²/2 + (n/2) log(2π)`. -/
def canonicalPotential (n : ℕ) (x : Euclidean n) : ℝ :=
  ‖x‖ ^ 2 / 2 + normalizingConstant n

/-- The standard Gaussian density `(2π)^{-n/2} e^{-‖x‖²/2}`. -/
def canonicalDensity (n : ℕ) (x : Euclidean n) : ℝ :=
  Real.rpow (2 * Real.pi) (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2)

/-- The optimal Lipschitz constant: the infimum of the nonnegative Lipschitz constants. -/
def optimalLipschitzNorm {n : ℕ} (g : Euclidean n → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible g)

/-- The standard Gaussian measure is the probability measure with density `e^{-V}` for the
Gaussian potential `V`, and Lipschitz functions of every random vector with this law
concentrate, with one absolute constant `C` chosen before the dimension. Integrability,
normalization, the density of the law and sub-Gaussianity are conclusions. -/
def gaussianPotentialStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    let gamma : Measure (Euclidean n) := NumStability.standardGaussianEuclideanMeasure n
    (∀ x : Euclidean n,
      0 < canonicalDensity n x ∧
      canonicalDensity n x = Real.exp (-canonicalPotential n x)) ∧
    Integrable (fun x : Euclidean n => Real.exp (-canonicalPotential n x)) volume ∧
    (∫ x : Euclidean n, Real.exp (-canonicalPotential n x) ∂volume) = 1 ∧
    IsProbabilityMeasure gamma ∧
    gamma = (volume : Measure (Euclidean n)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-canonicalPotential n x))) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Euclidean n),
      Measurable X → HasLaw X gamma P →
        (∀ A : Set (Euclidean n), MeasurableSet A →
          P.real (X ⁻¹' A) = (∫ x in A, Real.exp (-canonicalPotential n x) ∂volume) ∧
          P (X ⁻¹' A) = (∫⁻ x in A, ENNReal.ofReal (Real.exp (-canonicalPotential n x)) ∂volume)) ∧
        (∀ g : Euclidean n → ℝ, (nonnegativeAdmissible g).Nonempty →
          let Y : Ω → ℝ := fun ω => g (X ω)
          Integrable Y P ∧
          IsSubGaussian P (fun ω => Y ω - ∫ z, Y z ∂P) ∧
          PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
            ENNReal.ofReal (C * optimalLipschitzNorm g))

end NumStability.HDP.Contract.GaussianPotential

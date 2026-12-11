import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Lieb's inequality for random symmetric matrices

Let `H` be a fixed real symmetric `n × n` matrix and `Z` a measurable, almost surely symmetric
random `n × n` matrix on a probability space such that the matrix exponential `exp(Z)` is
(Bochner) integrable. Then `M = 𝔼 exp(Z)` is positive semidefinite and invertible,
`tr exp(H + Z)` is integrable, a spectral logarithm `L = log M` and a spectral exponential
`E = exp(H + L)` exist, and for every such `L` and `E`
`𝔼 tr exp(H + Z) ≤ tr E`, that is, `𝔼 tr exp(H + Z) ≤ tr exp(H + log 𝔼 exp(Z))`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.Elementwise

/-- Lieb's inequality `𝔼 tr exp(H + Z) ≤ tr exp(H + log 𝔼 exp(Z))` for a fixed symmetric `H`
and a random symmetric matrix `Z` with integrable exponential. -/
def liebInequalityRandomMatrixStatement : Prop :=
  ∀ n : ℕ,
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (H : RealMatrix n) (Z : Ω → RealMatrix n),
      RawSymmetric H →
      Measurable Z →
      (∀ᵐ ω ∂μ, RawSymmetric (Z ω)) →
      Integrable (fun ω =>
        (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω))) μ →
      let M : RealMatrix n := ∫ ω,
        (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (Z ω)) ∂μ
      RawPSD M ∧ IsUnit M ∧
        Integrable (fun ω => Matrix.trace
          (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (H + Z ω))) μ ∧
        (∃ L E : RealMatrix n,
          RawSpectralImage M Real.log L ∧
            RawSpectralImage (H + L) Real.exp E) ∧
        (∀ L E : RealMatrix n,
          RawSpectralImage M Real.log L →
          RawSpectralImage (H + L) Real.exp E →
            (∫ ω, Matrix.trace
              (show Matrix (Fin n) (Fin n) ℝ from NormedSpace.exp (H + Z ω)) ∂μ) ≤
              Matrix.trace E)

end NumStability.HDP.Contract

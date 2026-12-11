import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Expected covariance error from a bounded centered increment

The statement asserts one absolute constant `C > 0` with the following property. Let `X` be a
random vector in `ℝⁿ` (`n ≥ 2`) with finite second moment, let `Σ = E[X Xᵀ]` be its uncentered
second-moment matrix, and suppose that the centered rank-one matrix `X Xᵀ - Σ` has operator norm
at most `M` almost surely. For `m ≥ 1` independent copies `X₁, …, Xₘ` of `X` on any probability
space, the summands `Zᵢ = Xᵢ Xᵢᵀ - Σ` are integrable with integrable squares, mean zero,
symmetric, independent, identically distributed and bounded by `M` (so `M ≥ 0`); the matrix
variance `σ² = ‖∑ᵢ E Zᵢ²‖` equals `m ‖E (X Xᵀ - Σ)²‖`; and the sample second-moment matrix
`Σₘ = m⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` satisfies
`E ‖Σₘ - Σ‖ = m⁻¹ E ‖∑ᵢ Zᵢ‖ ≤ (C / m) (σ √(log n) + M log n)`.
Matrix norms are Euclidean operator norms; matrix expectations are Bochner integrals for the
entrywise norm and the Borel σ-algebra on real `n × n` matrices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- Expected operator-norm error of the sample second-moment matrix of iid copies of a vector
whose centered rank-one matrix is bounded by `M`, with the matrix variance computed explicitly. -/
def covarianceBernsteinApplicationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n →
      letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
      letI : MeasurableSpace (RealMatrix n) := borel _
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin n)),
        Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
        let A : Ω → RealMatrix n := fun ω => Matrix.vecMulVec (X ω) (X ω)
        let Sigma : RealMatrix n := ∫ ω, A ω ∂P
        let Zpop : Ω → RealMatrix n := fun ω => A ω - Sigma
        ∀ M : ℝ,
          (∀ᵐ ω ∂P, NumStability.realMatrixOperatorNorm (Zpop ω) ≤ M) →
        ∀ m : ℕ, 0 < m →
        ∀ (Ωs : Type v) [MeasurableSpace Ωs] (Q : Measure Ωs) [IsProbabilityMeasure Q]
          (Xi : Fin m → Ωs → EuclideanSpace ℝ (Fin n)),
          (∀ i, Measurable (Xi i)) → iIndepFun Xi Q →
          (∀ i, IdentDistrib (Xi i) X Q P) →
          let Z : Fin m → Ωs → RealMatrix n := fun i ω =>
            Matrix.vecMulVec (Xi i ω) (Xi i ω) - Sigma
          let Sigma_m : Ωs → RealMatrix n := fun ω => (m : ℝ)⁻¹ •
            (∑ i : Fin m, Matrix.vecMulVec (Xi i ω) (Xi i ω))
          let error : Ωs → ℝ := fun ω =>
            NumStability.realMatrixOperatorNorm (Sigma_m ω - Sigma)
          let sumNorm : Ωs → ℝ := fun ω =>
            NumStability.realMatrixOperatorNorm (∑ i : Fin m, Z i ω)
          let V : RealMatrix n := ∫ ω, (Zpop ω) ^ 2 ∂P
          let sigma2 : ℝ := NumStability.realMatrixOperatorNorm
            (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂Q)
          let sigma : ℝ := Real.sqrt sigma2
          0 ≤ M ∧
            Integrable A P ∧ Integrable Zpop P ∧
            Integrable (fun ω => (Zpop ω) ^ 2) P ∧
            (∀ i, Integrable (Z i) Q) ∧
            (∀ i, Integrable (fun ω => (Z i ω) ^ 2) Q) ∧
            (∀ i, (∫ ω, Z i ω ∂Q) = 0) ∧
            (∀ i ω, RawSymmetric (Z i ω)) ∧
            iIndepFun Z Q ∧ (∀ i, IdentDistrib (Z i) Zpop Q P) ∧
            (∀ i, ∀ᵐ ω ∂Q, NumStability.realMatrixOperatorNorm (Z i ω) ≤ M) ∧
            Integrable error Q ∧ Integrable sumNorm Q ∧
            0 ≤ sigma ∧ sigma ^ 2 = sigma2 ∧
            sigma2 = (m : ℝ) * NumStability.realMatrixOperatorNorm V ∧
            (∫ ω, error ω ∂Q) = (m : ℝ)⁻¹ * (∫ ω, sumNorm ω ∂Q) ∧
            (∫ ω, error ω ∂Q) ≤ (C / (m : ℝ)) *
              (sigma * Real.sqrt (Real.log (n : ℝ)) + M * Real.log (n : ℝ))

end NumStability.HDP.Contract

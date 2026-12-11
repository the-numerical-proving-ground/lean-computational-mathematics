import ComputationalMathematics.Analysis.OperatorNorms.CoordinateFormula
import ComputationalMathematics.Analysis.Probability.Expectation.Defs
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFCoordinateNorm.Signature

/-!
# Matrix log-MGF bound

Let `n ≥ 1`, `N ≥ 1`, and let `X₁, …, X_N` be measurable random real `n × n` matrices that are
almost surely symmetric, centered, independent and almost surely bounded in operator norm by a
real number `K`. Let `θ ≥ 0`, `S = ∑ᵢ Xᵢ`, `Mᵢ = 𝔼 exp(θ Xᵢ)` and `Y = exp(θ λ_max(S))`.
Then the matrices `exp(θ Xᵢ)` and the function `Y` are integrable, every `Mᵢ` is positive
semidefinite and invertible, spectral logarithms `Lᵢ = log Mᵢ` exist, and for every choice of
them `𝔼 Y ≤ tr exp(∑ᵢ Lᵢ)`.

Independence is the product formula for preimages of Borel sets of matrices
(`IndependentMatrixEvents`); the matrix exponential is the power series `∑ₖ Aᵏ / k!`
(`matrixExp`); matrix means are entrywise Lebesgue expectations (`coordinateExpectation`) and
`𝔼 Y` is the Lebesgue expectation `expectation`; the operator norm is the coordinate formula
`realMatrixCoordinateOperatorNorm`.
-/

noncomputable section
universe u
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixLogMomentGeneratingFunction

open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation

/-- Mutual independence of the random matrices `X i`: for every finite set `I` of indices and
Borel sets `A i` of matrices, `μ (⋂ i ∈ I, X i ⁻¹' A i) = ∏ i ∈ I, μ (X i ⁻¹' A i)`. -/
def IndependentMatrixEvents {Ω : Type u} [MeasurableSpace Ω] {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → RealMatrix n) : Prop :=
  letI : MeasurableSpace (RealMatrix n) := borel _
  ∀ (I : Finset (Fin N)) (A : Fin N → Set (RealMatrix n)),
    (∀ i ∈ I, MeasurableSet (A i)) →
      μ (⋂ i ∈ I, X i ⁻¹' A i) = ∏ i ∈ I, μ (X i ⁻¹' A i)

/-- The matrix exponential as the power series `∑ₖ (k!)⁻¹ • Aᵏ`. -/
def matrixExp {n : ℕ} (A : RealMatrix n) : RealMatrix n :=
  ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k

set_option backward.isDefEq.respectTransparency false in
/-- The matrix log-MGF bound `𝔼 exp(θ λ_max(S)) ≤ tr exp(∑ᵢ log 𝔼 exp(θ Xᵢ))` for a nonempty
family of bounded, centered, independent symmetric random matrices. Matrix means are entrywise
Lebesgue expectations and the scalar mean is the Lebesgue expectation. -/
def matrixLogMGFStatement : Prop :=
  ∀ n N : ℕ, 0 < n → 0 < N →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin N → Ω → RealMatrix n) (K : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω)) →
      (∀ i, coordinateExpectation μ (X i) = 0) →
      (∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K) →
      IndependentMatrixEvents μ X →
      ∀ θ : ℝ, 0 ≤ θ →
        let S : Ω → RealMatrix n := fun ω => ∑ i, X i ω
        let M : Fin N → RealMatrix n :=
          fun i => coordinateExpectation μ (fun ω => matrixExp (θ • X i ω))
        let Y : Ω → ℝ :=
          fun ω => Real.exp (θ * MatrixLogMGFCoordinateNorm.largestEigenvalue (S ω))
        (∀ i, Integrable (fun ω => matrixExp (θ • X i ω)) μ) ∧
        (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
        Integrable Y μ ∧
        (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
        (∀ L : Fin N → RealMatrix n,
          (∀ i, RawSpectralImage (M i) Real.log (L i)) →
          expectation μ Y ≤ Matrix.trace (matrixExp (∑ i, L i)))

end NumStability.HDP.Contract.MatrixLogMomentGeneratingFunction

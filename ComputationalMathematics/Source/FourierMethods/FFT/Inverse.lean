/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.FFT.ForwardPerturbation

namespace NumStability

open scoped Matrix.Norms.L2Operator
open ComplexConjugate

/-!
# The rounded inverse FFT as a conjugated forward FFT

The inverse-transform implementation used here is the standard identity
`F_n⁻¹ x = n⁻¹ conj (F_n (conj x))`.  Thus a perturbation matrix produced by
the literal forward executor gives an inverse-transform perturbation with the
printed extra factor `n⁻¹`; no inverse-stage error certificate is assumed.
-/

/-- Entrywise complex conjugation of a finite matrix. -/
noncomputable def EntrywiseConjugateMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => conj (A i j)

/-- Coordinatewise conjugation on complex Euclidean space. -/
noncomputable def ConjugateEuclidean {n : ℕ}
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => conj (WithLp.ofLp x i))

theorem conjugateEuclidean_norm {n : ℕ}
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖ConjugateEuclidean x‖ = ‖x‖ := by
  have hsquares : ‖ConjugateEuclidean x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [ConjugateEuclidean]
  nlinarith [norm_nonneg (ConjugateEuclidean x), norm_nonneg x]

/-- Entrywise conjugation preserves the spectral norm. -/
theorem entrywiseConjugateMatrix_norm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖EntrywiseConjugateMatrix A‖ = ‖A‖ := by
  have haction (M : Matrix (Fin n) (Fin n) ℂ)
      (x : EuclideanSpace ℂ (Fin n)) :
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
          (EntrywiseConjugateMatrix M) x =
        ConjugateEuclidean
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M
            (ConjugateEuclidean x)) := by
    ext i
    simp [EntrywiseConjugateMatrix, ConjugateEuclidean,
      Matrix.mulVec, dotProduct]
  have hle (M : Matrix (Fin n) (Fin n) ℂ) :
      ‖EntrywiseConjugateMatrix M‖ ≤ ‖M‖ := by
    change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (EntrywiseConjugateMatrix M)‖ ≤ ‖M‖
    refine ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (EntrywiseConjugateMatrix M)).opNorm_le_bound
        (norm_nonneg M) ?_
    intro x
    rw [haction]
    rw [conjugateEuclidean_norm]
    simpa only [conjugateEuclidean_norm] using!
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M).le_opNorm
        (ConjugateEuclidean x))
  apply le_antisymm (hle A)
  have hinvolution :
      EntrywiseConjugateMatrix
          (EntrywiseConjugateMatrix A) = A := by
    ext i j
    simp [EntrywiseConjugateMatrix]
  simpa [hinvolution] using hle (EntrywiseConjugateMatrix A)

/-- Conjugating a matrix-vector product conjugates the matrix entries and the
input coordinates. -/
theorem entrywiseConjugateMatrix_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (EntrywiseConjugateMatrix A).mulVec x =
      fun i => conj (A.mulVec (fun j => conj (x j)) i) := by
  funext i
  simp [EntrywiseConjugateMatrix, Matrix.mulVec, dotProduct]

/-- The exact inverse DFT is the scaled entrywise conjugate of the symmetric
forward DFT. -/
theorem dftInverse_eq_scaled_entrywiseConjugate (n : ℕ) :
    DFTInverse n =
      ((n : ℂ)⁻¹) • EntrywiseConjugateMatrix (fourierDFT n) := by
  ext i j
  simp [DFTInverse, fourierDFT,
    fourierVandermondeScaledAdjoint,
    EntrywiseConjugateMatrix, Matrix.smul_apply,
    fourierVandermonde_symm]

/-- Standard inverse-FFT executor formed from any concrete forward executor.
The later producer instantiates `forward` with the literal rounded radix-2
implementation. -/
noncomputable def RoundedInverseFromForward {n : ℕ}
    (forward : (Fin n → ℂ) → Fin n → ℂ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ((n : ℂ)⁻¹) * conj (forward (fun j => conj (x j)) i)

/-- The inverse perturbation produced from a forward perturbation. -/
noncomputable def InversePerturbationFromForward {n : ℕ}
    (Delta : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((n : ℂ)⁻¹) • EntrywiseConjugateMatrix Delta

/-- A concrete forward-stage matrix equation yields the inverse-stage matrix
equation for the standard conjugated-forward implementation. -/
theorem roundedInverseFromForward_representation {n : ℕ}
    (forward : (Fin n → ℂ) → Fin n → ℂ)
    (x : Fin n → ℂ) (Delta : Matrix (Fin n) (Fin n) ℂ)
    (hforward :
      forward (fun j => conj (x j)) =
        (fourierDFT n + Delta).mulVec (fun j => conj (x j))) :
    RoundedInverseFromForward forward x =
      (DFTInverse n +
        InversePerturbationFromForward Delta).mulVec x := by
  rw [dftInverse_eq_scaled_entrywiseConjugate]
  unfold RoundedInverseFromForward
    InversePerturbationFromForward
  rw [hforward]
  funext i
  simp [Matrix.add_mulVec, Matrix.smul_mulVec,
    entrywiseConjugateMatrix_mulVec]
  ring

/-- The inverse perturbation has exactly the source factor `n⁻¹` times the
forward perturbation norm. -/
theorem inversePerturbationFromForward_norm {n : ℕ}
    (Delta : Matrix (Fin n) (Fin n) ℂ) :
    ‖InversePerturbationFromForward Delta‖ =
      (n : ℝ)⁻¹ * ‖Delta‖ := by
  rw [InversePerturbationFromForward, norm_smul,
    entrywiseConjugateMatrix_norm]
  simp [norm_inv]

/-- Producer bridge with the printed inverse-FFT budget.  Its only premise is
the forward perturbation generated for the conjugated input. -/
theorem roundedInverseFromForward_exists_perturbation {n : ℕ}
    (forward : (Fin n → ℂ) → Fin n → ℂ)
    (x : Fin n → ℂ) (bound : ℝ)
    (hforward : ∃ Delta : Matrix (Fin n) (Fin n) ℂ,
      forward (fun j => conj (x j)) =
          (fourierDFT n + Delta).mulVec (fun j => conj (x j)) ∧
        ‖Delta‖ ≤ bound) :
    ∃ Delta3 : Matrix (Fin n) (Fin n) ℂ,
      RoundedInverseFromForward forward x =
          (DFTInverse n + Delta3).mulVec x ∧
        ‖Delta3‖ ≤ (n : ℝ)⁻¹ * bound := by
  rcases hforward with ⟨Delta, hstage, hbound⟩
  refine ⟨InversePerturbationFromForward Delta,
    roundedInverseFromForward_representation forward x Delta hstage, ?_⟩
  rw [inversePerturbationFromForward_norm]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (by positivity))

/-! ## Literal radix-2 inverse producer -/

/-- The actual inverse FFT used by the rounded circulant solver: conjugate the
input, run the literal rounded forward radix-2 executor, conjugate the output,
and scale exactly by `2⁻ᵗ`. -/
noncomputable def RoundedInverseRadix2FFTFin
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  RoundedInverseFromForward
    (RoundedRadix2FFTFin fp weight t) x

/-- The inverse perturbation obtained from the explicit rank-one forward
perturbation on the conjugated inverse-FFT input. -/
noncomputable def LiteralInversePerturbation
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ :=
  InversePerturbationFromForward
    (LiteralForwardPerturbation fp weight t (fun j => conj (x j)))

/-- The literal inverse executor has the source matrix-perturbation form. -/
theorem literalInverseFFT_representation
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    RoundedInverseRadix2FFTFin fp weight t x =
      (DFTInverse (2 ^ t) +
        LiteralInversePerturbation fp weight t x).mulVec x := by
  apply roundedInverseFromForward_representation
  exact literalForwardFFT_representation
    fp hgamma4 weight mu hmu hw t (fun j => conj (x j))

/-- The produced inverse perturbation has the sharp printed
`n⁻¹ f(n,u)` bound. -/
theorem literalInversePerturbation_norm_le
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    ‖LiteralInversePerturbation fp weight t x‖ ≤
      (((2 ^ t : ℕ) : ℝ)⁻¹) *
        fourierBound (2 ^ t) t
          (fourierEta mu (gamma fp 4)) := by
  rw [LiteralInversePerturbation,
    inversePerturbationFromForward_norm]
  exact mul_le_mul_of_nonneg_left
    (literalForwardPerturbation_norm_le
      fp hgamma4 weight mu hmu hw t (fun j => conj (x j)) hvalid)
    (inv_nonneg.mpr (by positivity))

/-- Producer form of the actual inverse-FFT stage, with no assumed inverse
trace or target equality. -/
theorem literalInverseFFT_exists_perturbation
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    ∃ Delta3 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ,
      RoundedInverseRadix2FFTFin fp weight t x =
          (DFTInverse (2 ^ t) + Delta3).mulVec x ∧
        ‖Delta3‖ ≤ (((2 ^ t : ℕ) : ℝ)⁻¹) *
          fourierBound (2 ^ t) t
            (fourierEta mu (gamma fp 4)) := by
  exact ⟨LiteralInversePerturbation fp weight t x,
    literalInverseFFT_representation
      fp hgamma4 weight mu hmu hw t x,
    literalInversePerturbation_norm_le
      fp hgamma4 weight mu hmu hw t x hvalid⟩

end NumStability

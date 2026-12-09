/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.FFT.Inverse

namespace NumStability

open scoped Matrix.Norms.L2Operator

/-!
# Quantitative backward stability

the statement immediate consequence of is now proved with the exact
Euclidean scaling of the forward and inverse DFT.  In particular, the explicit
inverse-transformed output error from the related development has the same relative
norm as the forward output error.
-/

/-- The inverse length-`2^t` DFT has spectral norm `1 / sqrt(2^t)`. -/
theorem dftInverse_l2_opNorm (t : ℕ) :
    ‖DFTInverse (2 ^ t)‖ =
      (Real.sqrt (((2 ^ t : ℕ) : ℝ)))⁻¹ := by
  rw [dftInverse_eq_scaled_entrywiseConjugate,
    norm_smul, entrywiseConjugateMatrix_norm,
    dft_l2_opNorm]
  have hscalar :
      ‖((((2 ^ t : ℕ) : ℂ))⁻¹)‖ = (((2 ^ t : ℕ) : ℝ))⁻¹ := by
    simp [norm_inv]
  rw [hscalar]
  have hspos : 0 < Real.sqrt (((2 ^ t : ℕ) : ℝ)) := by positivity
  have hsquare : (Real.sqrt (((2 ^ t : ℕ) : ℝ))) ^ 2 =
      (((2 ^ t : ℕ) : ℝ)) := by
    rw [Real.sq_sqrt]
    positivity
  field_simp [hspos.ne']
  nlinarith

/-- The unnormalized forward DFT scales every Euclidean vector norm exactly
by `sqrt(2^t)`. -/
theorem dftApply_finEuclideanNorm_eq
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    FinEuclideanNorm (dFTApply x) =
      Real.sqrt (((2 ^ t : ℕ) : ℝ)) * FinEuclideanNorm x := by
  let s := Real.sqrt (((2 ^ t : ℕ) : ℝ))
  have hspos : 0 < s := by dsimp [s]; positivity
  apply le_antisymm
  · exact dftApply_finEuclideanNorm_le t x
  · have hInv := Matrix.l2_opNorm_mulVec (DFTInverse (2 ^ t))
      (WithLp.toLp (2 : ENNReal) (dFTApply x) :
        EuclideanSpace ℂ (Fin (2 ^ t)))
    have hround :
        (DFTInverse (2 ^ t)).mulVec (dFTApply x) = x := by
      exact inverse_after_forward x
    have hle : FinEuclideanNorm x ≤
        s⁻¹ * FinEuclideanNorm (dFTApply x) := by
      rw [dftInverse_l2_opNorm] at hInv
      simpa [FinEuclideanNorm, hround, s] using hInv
    calc
      s * FinEuclideanNorm x ≤
          s * (s⁻¹ * FinEuclideanNorm (dFTApply x)) :=
        mul_le_mul_of_nonneg_left hle hspos.le
      _ = FinEuclideanNorm (dFTApply x) := by
        field_simp [hspos.ne']

/-- The scaled inverse DFT correspondingly divides every Euclidean norm by
`sqrt(2^t)`. -/
theorem dftInverseApply_finEuclideanNorm_eq
    (t : ℕ) (y : Fin (2 ^ t) → ℂ) :
    FinEuclideanNorm (DFTInverseApply y) =
      (Real.sqrt (((2 ^ t : ℕ) : ℝ)))⁻¹ * FinEuclideanNorm y := by
  let s := Real.sqrt (((2 ^ t : ℕ) : ℝ))
  have hspos : 0 < s := by dsimp [s]; positivity
  have hforward := dftApply_finEuclideanNorm_eq t
    (DFTInverseApply y)
  rw [forward_after_inverse] at hforward
  rw [inv_mul_eq_div]
  apply (eq_div_iff hspos.ne').2
  simpa [s, mul_comm] using hforward.symm

/-- The explicit backward perturbation has exactly the
same relative Euclidean norm as the output error, including the zero-input
case under Lean's total division. -/
theorem dft_backwardPerturbation_relative_norm
    (t : ℕ) (x yHat : Fin (2 ^ t) → ℂ) :
    FinEuclideanNorm
        (DFTBackwardPerturbation x yHat) /
        FinEuclideanNorm x =
      FinEuclideanNorm (yHat - dFTApply x) /
        FinEuclideanNorm (dFTApply x) := by
  rw [dftApply_finEuclideanNorm_eq]
  unfold DFTBackwardPerturbation
  change FinEuclideanNorm
      (DFTInverseApply (yHat - dFTApply x)) /
        FinEuclideanNorm x = _
  rw [dftInverseApply_finEuclideanNorm_eq]
  have hspos : 0 < Real.sqrt (((2 ^ t : ℕ) : ℝ)) := by positivity
  field_simp [hspos.ne']

/-- The literal Cooley--Tukey computation is normwise backward stable with
the same coefficient as. -/
theorem literalFFT_backward_stable
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    FinEuclideanNorm
        (DFTBackwardPerturbation x
          (RoundedRadix2FFTFin fp weight t x)) /
      FinEuclideanNorm x ≤
        RelativeFFTBound t (fourierEta mu (gamma fp 4)) := by
  let rho := RelativeFFTBound t (fourierEta mu (gamma fp 4))
  have heta : 0 ≤ fourierEta mu (gamma fp 4) := by
    unfold fourierEta
    exact add_nonneg hmu
      (mul_nonneg (gamma_nonneg fp hgamma4)
        (add_nonneg (Real.sqrt_nonneg _) hmu))
  have hrho : 0 ≤ rho :=
    relativeFFTBound_nonneg t
      (fourierEta mu (gamma fp 4)) heta hvalid
  by_cases hx : x = 0
  · subst x
    have herror := forwardFFTError_eq_zero_of_input_eq_zero
      fp hgamma4 weight mu hmu hw t (0 : Fin (2 ^ t) → ℂ) rfl
    have hyhat :
        RoundedRadix2FFTFin fp weight t
          (0 : Fin (2 ^ t) → ℂ) = 0 := by
      simpa [ForwardFFTError, dFTApply] using herror
    rw [hyhat]
    simpa [DFTBackwardPerturbation,
      FinEuclideanNorm, rho] using hrho
  · have hxnorm : 0 < FinEuclideanNorm x := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro hzero
      apply hx
      have hxE : (WithLp.toLp (2 : ENNReal) x :
          EuclideanSpace ℂ (Fin (2 ^ t))) = 0 := norm_eq_zero.mp hzero.symm
      have := congrArg WithLp.ofLp hxE
      simpa using this
    rw [dft_backwardPerturbation_relative_norm]
    apply (div_le_iff₀
      (by rw [dftApply_finEuclideanNorm_eq]; positivity)).2
    simpa [ForwardFFTError, rho] using
      forwardFFTError_norm_le_relative
        fp hgamma4 weight mu hmu hw t x hvalid

end NumStability

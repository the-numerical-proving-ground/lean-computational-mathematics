/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.CirculantSolves.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace NumStability

open scoped Matrix.Norms.L2Operator

/-!
# Produced forward-FFT perturbations for

This file turns the pointwise result for the literal rounded radix-2 executor
into the input-dependent matrix perturbations used in.
The rank-one construction is total: at a zero input it selects the zero matrix,
and its action theorem asks for (and the FFT proof derives) the necessary fact
that the output error is then zero.
-/

/-- A source-facing Euclidean norm for an ordinary `Fin`-indexed complex
vector. -/
noncomputable def FinEuclideanNorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ‖(WithLp.toLp (2 : ENNReal) x : EuclideanSpace ℂ (Fin n))‖

/-- The zero-safe rank-one matrix that sends `x` to `error` when that action is
algebraically possible.  For `x ≠ 0` this is
`error * xᴴ / ‖x‖₂²`; for `x = 0` it is the zero matrix. -/
noncomputable def RankOneActionPerturbation {n : ℕ}
    (error x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  if x = 0 then 0
  else
    ((FinEuclideanNorm x : ℂ) ^ 2)⁻¹ •
      Matrix.vecMulVec error (star x)

private theorem star_dot_self {n : ℕ} (x : Fin n → ℂ) :
    dotProduct (star x) x =
      (FinEuclideanNorm x : ℂ) ^ 2 := by
  let xE : EuclideanSpace ℂ (Fin n) := WithLp.toLp (2 : ENNReal) x
  calc
    dotProduct (star x) x = dotProduct x (star x) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = inner ℂ xE xE := by
      exact (EuclideanSpace.inner_toLp_toLp x x).symm
    _ = (‖xE‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K xE
    _ = (FinEuclideanNorm x : ℂ) ^ 2 := by
      rfl

/-- The zero-safe rank-one matrix has the requested action whenever the target
error vanishes at a zero input.  This premise is necessary: no matrix can map
the zero vector to a nonzero error. -/
theorem rankOneActionPerturbation_mulVec {n : ℕ}
    (error x : Fin n → ℂ) (hzero : x = 0 → error = 0) :
    (RankOneActionPerturbation error x).mulVec x = error := by
  by_cases hx : x = 0
  · subst x
    simp [RankOneActionPerturbation, hzero rfl]
  · rw [RankOneActionPerturbation, ite_eq_right hx,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      star_dot_self]
    have hnorm : FinEuclideanNorm x ≠ 0 := by
      intro h
      have hxE : (WithLp.toLp (2 : ENNReal) x :
          EuclideanSpace ℂ (Fin n)) = 0 := norm_eq_zero.mp h
      apply hx
      have := congrArg WithLp.ofLp hxE
      simpa using this
    have hnormC : (FinEuclideanNorm x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm
    ext i
    simp only [op_smul_eq_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hnormC]

/-- The operator `2`-norm of an unscaled complex outer product. -/
theorem vecMulVec_l2_opNorm {n : ℕ}
    (error x : Fin n → ℂ) :
    ‖(Matrix.vecMulVec error (star x) : Matrix (Fin n) (Fin n) ℂ)‖ =
      FinEuclideanNorm error * FinEuclideanNorm x := by
  let eE : EuclideanSpace ℂ (Fin n) := WithLp.toLp (2 : ENNReal) error
  let xE : EuclideanSpace ℂ (Fin n) := WithLp.toLp (2 : ENNReal) x
  have hrank := InnerProductSpace.symm_toEuclideanLin_rankOne eE xE
  rw [← hrank, Matrix.l2_opNorm_def]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hclm :
      LinearMap.toContinuousLinearMap
          (InnerProductSpace.rankOne ℂ eE xE).toLinearMap =
        InnerProductSpace.rankOne ℂ eE xE := by
    ext z
    rfl
  rw [hclm]
  simp [eE, xE, FinEuclideanNorm]

/-- The zero-safe producer has the standard rank-one operator-norm bound. -/
theorem rankOneActionPerturbation_norm_le {n : ℕ}
    (error x : Fin n → ℂ) :
    ‖RankOneActionPerturbation error x‖ ≤
      FinEuclideanNorm error / FinEuclideanNorm x := by
  by_cases hx : x = 0
  · subst x
    simp [RankOneActionPerturbation, FinEuclideanNorm]
  · rw [RankOneActionPerturbation, ite_eq_right hx, norm_smul,
      vecMulVec_l2_opNorm]
    have hnorm : 0 < FinEuclideanNorm x := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro h
      apply hx
      have hxE : (WithLp.toLp (2 : ENNReal) x :
          EuclideanSpace ℂ (Fin n)) = 0 := norm_eq_zero.mp h.symm
      have := congrArg WithLp.ofLp hxE
      simpa using this
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnorm]
    apply le_of_eq
    field_simp [hnorm.ne']

/-- The unnormalized DFT has the standard column Gram matrix. -/
theorem dft_conjTranspose_mul_self (t : ℕ) :
    Matrix.conjTranspose (fourierDFT (2 ^ t)) * fourierDFT (2 ^ t) =
      ((2 ^ t : ℕ) : ℂ) • (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, fourierDFT, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply]
  simpa [smul_eq_mul] using
    (fourierVandermonde_column_gram i j)

/-- The unnormalized length-`2^t` DFT has operator `2`-norm `sqrt (2^t)`. -/
theorem dft_l2_opNorm (t : ℕ) :
    ‖fourierDFT (2 ^ t)‖ = Real.sqrt (((2 ^ t : ℕ) : ℝ)) := by
  have hgram := congrArg norm (dft_conjTranspose_mul_self t)
  have hnonempty : Nonempty (Fin (2 ^ t)) := Fin.pos_iff_nonempty.mp (by positivity)
  letI : Nonempty (Fin (2 ^ t)) := hnonempty
  have hone :
      ‖(1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ)‖ = 1 := by
    rw [show (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ) =
        Matrix.diagonal 1 by ext i j; simp [Matrix.one_apply]]
    rw [Matrix.l2_opNorm_diagonal]
    simp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, norm_smul, hone,
    mul_one, Complex.norm_natCast] at hgram
  calc
    ‖fourierDFT (2 ^ t)‖ = Real.sqrt (‖fourierDFT (2 ^ t)‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (((2 ^ t : ℕ) : ℝ)) := by
      rw [pow_two, hgram]

/-- The ordinary input vector, reindexed into the little-endian recursive
domain consumed by the literal decimation-in-time executor. -/
def Radix2BinaryInput (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    RadixTwoBitIndex t → ℂ :=
  fun p => x (BitIndexLEEquiv t p)

/-- Literal rounded forward FFT, exposed in ordinary DFT output order. -/
noncomputable def RoundedRadix2FFTFin
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  fun k => RoundedRadix2FFT fp weight t
    (Radix2BinaryInput t x) ((BitIndexBEEquiv t).symm k)

/-- The exact literal FFT, with the same input and output reindexings, is the
canonical DFT action. -/
theorem radix2FFTFin_eq_dftApply
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) (k : Fin (2 ^ t)) :
    radix2FFT t (Radix2BinaryInput t x)
        ((BitIndexBEEquiv t).symm k) =
      dFTApply x k := by
  simpa [Radix2BinaryInput] using
    (Radix2FFT_eq_dftApply t
      (Radix2BinaryInput t x)
      ((BitIndexBEEquiv t).symm k))

/-- Pointwise output error of the literal rounded executor in ordinary DFT
order. -/
noncomputable def ForwardFFTError
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  RoundedRadix2FFTFin fp weight t x - dFTApply x

private theorem finEuclideanNorm_reindex_be
    (t : ℕ) (z : RadixTwoBitIndex t → ℂ) :
    FinEuclideanNorm
        (fun k => z ((BitIndexBEEquiv t).symm k)) =
      BinaryEuclideanNorm t z := by
  rw [← binaryVecNorm2_eq_euclideanNorm]
  unfold FinEuclideanNorm BinaryVecNorm2
  rw [complexVecLpNorm_two_eq_toLp]

/-- The ordinary-index error is exactly the big-endian transport of the
literal recursive executor's error. -/
theorem forwardFFTError_apply
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) (k : Fin (2 ^ t)) :
    ForwardFFTError fp weight t x k =
      (RoundedRadix2FFT fp weight t
          (Radix2BinaryInput t x) -
        radix2FFT t (Radix2BinaryInput t x))
        ((BitIndexBEEquiv t).symm k) := by
  simp only [ForwardFFTError, RoundedRadix2FFTFin,
    Pi.sub_apply]
  rw [radix2FFTFin_eq_dftApply]

/-- Fin-index form of the literal pointwise forward-error theorem. -/
theorem forwardFFTError_norm_le
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    FinEuclideanNorm (ForwardFFTError fp weight t x) ≤
      ((1 + fourierEta mu (gamma fp 4)) ^ t - 1) *
        FinEuclideanNorm (dFTApply x) := by
  let binaryError :=
    RoundedRadix2FFT fp weight t (Radix2BinaryInput t x) -
      radix2FFT t (Radix2BinaryInput t x)
  let exactBinary :=
    radix2FFT t (Radix2BinaryInput t x)
  have hbound := roundedRadix2FFT_euclidean_forward_bound
    fp hgamma4 weight mu hmu hw t (Radix2BinaryInput t x)
  have herror : ForwardFFTError fp weight t x =
      fun k => binaryError ((BitIndexBEEquiv t).symm k) := by
    funext k
    exact forwardFFTError_apply fp weight t x k
  have hexact : dFTApply x =
      fun k => exactBinary ((BitIndexBEEquiv t).symm k) := by
    funext k
    exact (radix2FFTFin_eq_dftApply t x k).symm
  rw [herror, hexact, finEuclideanNorm_reindex_be,
    finEuclideanNorm_reindex_be]
  exact hbound

private theorem finEuclideanNorm_eq_zero_iff {n : ℕ}
    (x : Fin n → ℂ) : FinEuclideanNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hxE : (WithLp.toLp (2 : ENNReal) x :
        EuclideanSpace ℂ (Fin n)) = 0 := norm_eq_zero.mp h
    have := congrArg WithLp.ofLp hxE
    simpa using this
  · intro h
    subst x
    simp [FinEuclideanNorm]

/-- The DFT action is bounded by its sharp operator norm. -/
theorem dftApply_finEuclideanNorm_le
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    FinEuclideanNorm (dFTApply x) ≤
      Real.sqrt (((2 ^ t : ℕ) : ℝ)) * FinEuclideanNorm x := by
  simpa [FinEuclideanNorm, dFTApply,
    dft_l2_opNorm] using
      Matrix.l2_opNorm_mulVec (fourierDFT (2 ^ t))
        (WithLp.toLp (2 : ENNReal) x : EuclideanSpace ℂ (Fin (2 ^ t)))

private theorem fourierEta_nonneg
    (fp : FPModel) (hgamma4 : gammaValid fp 4) (mu : ℝ) (hmu : 0 ≤ mu) :
    0 ≤ fourierEta mu (gamma fp 4) := by
  unfold fourierEta
  exact add_nonneg hmu
    (mul_nonneg (gamma_nonneg fp hgamma4)
      (add_nonneg (Real.sqrt_nonneg _) hmu))

/-- At a zero input the literal FFT error is zero, derived from the proved
forward-error inequality rather than assumed as an extra executor premise. -/
theorem forwardFFTError_eq_zero_of_input_eq_zero
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) (hx : x = 0) :
    ForwardFFTError fp weight t x = 0 := by
  subst x
  have hbound := forwardFFTError_norm_le
    fp hgamma4 weight mu hmu hw t (0 : Fin (2 ^ t) → ℂ)
  have hle :
      FinEuclideanNorm
          (ForwardFFTError fp weight t (0 : Fin (2 ^ t) → ℂ)) ≤ 0 := by
    simpa [dFTApply, FinEuclideanNorm] using hbound
  apply (finEuclideanNorm_eq_zero_iff _).mp
  exact le_antisymm hle (norm_nonneg _)

/-- The concrete input-dependent rank-one perturbation produced for one
literal rounded forward FFT run. -/
noncomputable def LiteralForwardPerturbation
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ :=
  RankOneActionPerturbation
    (ForwardFFTError fp weight t x) x

/-- The produced perturbation sends the input to the literal forward FFT
error, including the honestly discharged zero-input case. -/
theorem literalForwardPerturbation_mulVec
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    (LiteralForwardPerturbation fp weight t x).mulVec x =
      ForwardFFTError fp weight t x := by
  apply rankOneActionPerturbation_mulVec
  intro hx
  exact forwardFFTError_eq_zero_of_input_eq_zero
    fp hgamma4 weight mu hmu hw t x hx

/-- now as a produced matrix action for the literal rounded
executor rather than a postulated computed matrix. -/
theorem literalForwardFFT_representation
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ) :
    RoundedRadix2FFTFin fp weight t x =
      (fourierDFT (2 ^ t) +
        LiteralForwardPerturbation fp weight t x).mulVec x := by
  rw [Matrix.add_mulVec,
    literalForwardPerturbation_mulVec fp hgamma4 weight mu hmu hw]
  funext k
  simp [ForwardFFTError, dFTApply]

/-- The literal executor's absolute error with the
relative coefficient. -/
theorem forwardFFTError_norm_le_relative
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    FinEuclideanNorm (ForwardFFTError fp weight t x) ≤
      RelativeFFTBound t (fourierEta mu (gamma fp 4)) *
        FinEuclideanNorm (dFTApply x) := by
  exact (forwardFFTError_norm_le
    fp hgamma4 weight mu hmu hw t x).trans
      (mul_le_mul_of_nonneg_right
        (product_bound t
          (fourierEta mu (gamma fp 4))
          (fourierEta_nonneg fp hgamma4 mu hmu) hvalid)
        (norm_nonneg _))

/-- The produced rank-one perturbation satisfies the sharp operator-`2` norm
budget `f(n,u) = sqrt(n) * t*eta/(1-t*eta)`. -/
theorem literalForwardPerturbation_norm_le
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    ‖LiteralForwardPerturbation fp weight t x‖ ≤
      fourierBound (2 ^ t) t (fourierEta mu (gamma fp 4)) := by
  let eta := fourierEta mu (gamma fp 4)
  have heta : 0 ≤ eta := fourierEta_nonneg fp hgamma4 mu hmu
  have hrelative : 0 ≤ RelativeFFTBound t eta :=
    relativeFFTBound_nonneg t eta heta hvalid
  by_cases hx : x = 0
  · subst x
    simpa [LiteralForwardPerturbation,
      RankOneActionPerturbation, eta] using
        (fourierBound_nonneg (2 ^ t) t eta heta hvalid)
  · have hxnorm : 0 < FinEuclideanNorm x := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro h
      exact hx ((finEuclideanNorm_eq_zero_iff x).mp h.symm)
    have herror := forwardFFTError_norm_le_relative
      fp hgamma4 weight mu hmu hw t x hvalid
    have hdft := dftApply_finEuclideanNorm_le t x
    calc
      ‖LiteralForwardPerturbation fp weight t x‖ ≤
          FinEuclideanNorm (ForwardFFTError fp weight t x) /
            FinEuclideanNorm x :=
        rankOneActionPerturbation_norm_le _ _
      _ ≤ (RelativeFFTBound t eta *
            FinEuclideanNorm (dFTApply x)) /
          FinEuclideanNorm x := by
        exact (div_le_div_iff_of_pos_right hxnorm).2 herror
      _ ≤ (RelativeFFTBound t eta *
            (Real.sqrt (((2 ^ t : ℕ) : ℝ)) * FinEuclideanNorm x)) /
          FinEuclideanNorm x := by
        apply (div_le_div_iff_of_pos_right hxnorm).2
        exact mul_le_mul_of_nonneg_left hdft hrelative
      _ = Real.sqrt (((2 ^ t : ℕ) : ℝ)) *
          RelativeFFTBound t eta := by
        field_simp [hxnorm.ne']
      _ = fourierBound (2 ^ t) t
          (fourierEta mu (gamma fp 4)) := by
        rfl

/-- Producer form of the relation: an explicit perturbation, its exact action on the
given input, and its source norm budget all follow from the literal executor. -/
theorem literalForwardFFT_exists_perturbation
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (x : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    ∃ Delta : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ,
      RoundedRadix2FFTFin fp weight t x =
          (fourierDFT (2 ^ t) + Delta).mulVec x ∧
        ‖Delta‖ ≤
          fourierBound (2 ^ t) t (fourierEta mu (gamma fp 4)) := by
  exact ⟨LiteralForwardPerturbation fp weight t x,
    literalForwardFFT_representation
      fp hgamma4 weight mu hmu hw t x,
    literalForwardPerturbation_norm_le
      fp hgamma4 weight mu hmu hw t x hvalid⟩

/-- Both forward FFTs in the equation, instantiated by the literal rounded
radix-2 executor and its two independently produced input-dependent rank-one
perturbations. -/
noncomputable def RadixTwoRecurrenceLiteralExecution
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (c b : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1) :
    RadixTwoExecutionTrace (fourierDFT (2 ^ t)) c b
      (fourierBound (2 ^ t) t
        (fourierEta mu (gamma fp 4))) where
  delta1 := LiteralForwardPerturbation fp weight t c
  delta2 := LiteralForwardPerturbation fp weight t b
  dHat := RoundedRadix2FFTFin fp weight t c
  gHat := RoundedRadix2FFTFin fp weight t b
  d_stage := literalForwardFFT_representation
    fp hgamma4 weight mu hmu hw t c
  g_stage := literalForwardFFT_representation
    fp hgamma4 weight mu hmu hw t b
  delta1_bound := literalForwardPerturbation_norm_le
    fp hgamma4 weight mu hmu hw t c hvalid
  delta2_bound := literalForwardPerturbation_norm_le
    fp hgamma4 weight mu hmu hw t b hvalid

end NumStability

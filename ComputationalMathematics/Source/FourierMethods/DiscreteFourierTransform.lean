/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds
import ComputationalMathematics.Analysis.Rounding

namespace NumStability

open scoped BigOperators
open ComplexConjugate

/-! # Exact DFT and FFT error coefficients

The exact DFT foundations are shared with. This module exposes
DFT operations, proves the forward/inverse round trip, and formalizes
the scalar accumulation step used in. The implementation-level
Cooley--Tukey factorization and rounded FFT execution are recorded as open
dependencies in the analysis notes.
-/

/-- The DFT matrix `F_n`, with zero-based `Fin` indices. -/
noncomputable def fourierDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fourierVandermonde n)

/-- The displayed inverse transform `F_n⁻¹ = n⁻¹ F_nᴴ`. -/
noncomputable def DFTInverse (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fourierVandermondeScaledAdjoint n)

/-- Source-facing action of the DFT matrix. -/
noncomputable def dFTApply {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  (fourierDFT n).mulVec x

/-- Source-facing action of the inverse DFT matrix. -/
noncomputable def DFTInverseApply {n : ℕ} (y : Fin n → ℂ) : Fin n → ℂ :=
  (DFTInverse n).mulVec y

/-- The roots-of-unity proof supplies the exact left-inverse identity
needed in. -/
theorem dftInverse_mul_dft (n : ℕ) :
    DFTInverse n * fourierDFT n = 1 := by
  ext s t
  simpa [DFTInverse, fourierDFT, Matrix.mul_apply, Matrix.one_apply]
    using scaledAdjoint_mul_fourierVandermonde (n := n) s t

/-- The scaled adjoint is also a right inverse. -/
theorem dft_mul_dftInverse (n : ℕ) :
    fourierDFT n * DFTInverse n = 1 := by
  ext r q
  simpa [DFTInverse, fourierDFT, Matrix.mul_apply, Matrix.one_apply]
    using fourierVandermonde_mul_scaledAdjoint (n := n) r q

/-- Exact inverse-after-forward DFT round trip. -/
theorem inverse_after_forward {n : ℕ} (x : Fin n → ℂ) :
    DFTInverseApply (dFTApply x) = x := by
  rw [DFTInverseApply, dFTApply, Matrix.mulVec_mulVec,
    dftInverse_mul_dft, Matrix.one_mulVec]

/-- Exact forward-after-inverse DFT round trip. -/
theorem forward_after_inverse {n : ℕ} (y : Fin n → ℂ) :
    dFTApply (DFTInverseApply y) = y := by
  rw [DFTInverseApply, dFTApply, Matrix.mulVec_mulVec,
    dft_mul_dftInverse, Matrix.one_mulVec]

/-- The exact backward-error representation behind the prose consequence of
Any computed transform is the exact DFT of the input plus the
explicit inverse-transformed output error. -/
noncomputable def DFTBackwardPerturbation {n : ℕ}
    (x yHat : Fin n → ℂ) : Fin n → ℂ :=
  (DFTInverse n).mulVec
    (yHat - (fourierDFT n).mulVec x)

theorem dft_backward_error_representation {n : ℕ}
    (x yHat : Fin n → ℂ) :
    (fourierDFT n).mulVec
        (x + DFTBackwardPerturbation x yHat) = yHat := by
  unfold DFTBackwardPerturbation
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
    dft_mul_dftInverse, Matrix.one_mulVec]
  simp

/-- an explicitly represented computed FFT weight with its
absolute-error certificate. -/
structure WeightApproximation (exact computed : ℂ) (mu : ℝ) where
  error : ℂ
  representation : computed = exact + error
  bound : ‖error‖ ≤ mu

/--  in subtraction form. -/
theorem fourierError_bound
    {exact computed : ℂ} {mu : ℝ}
    (h : WeightApproximation exact computed mu) :
    ‖computed - exact‖ ≤ mu := by
  rw [h.representation]
  simpa using h.bound

/-- The local relative perturbation coefficient `η` in. -/
noncomputable def fourierEta (mu gamma4 : ℝ) : ℝ :=
  mu + gamma4 * (Real.sqrt 2 + mu)

/-- The relative bound `tη/(1-tη)` displayed in. -/
noncomputable def RelativeFFTBound (t : ℕ) (eta : ℝ) : ℝ :=
  (t : ℝ) * eta / (1 - (t : ℝ) * eta)

/-- The scalar product-perturbation step.  This is a direct
reuse of the proved product lemma. -/
theorem product_bound
    (t : ℕ) (eta : ℝ) (heta : 0 ≤ eta)
    (hvalid : (t : ℝ) * eta < 1) :
    (1 + eta) ^ t - 1 ≤ RelativeFFTBound t eta := by
  let fp := FPModel.exactWithUnitRoundoff eta heta
  have hgammaValid : gammaValid fp t := by
    simpa [gammaValid, fp, FPModel.exactWithUnitRoundoff] using hvalid
  have hdelta : ∀ _i : Fin t, |eta| ≤ fp.u := by
    intro _i
    simp [fp, FPModel.exactWithUnitRoundoff, abs_of_nonneg heta]
  obtain ⟨theta, htheta, hproduct⟩ :=
    prod_error_bound fp t (fun _i => eta) hdelta hgammaValid
  have hpower : (1 + eta) ^ t = 1 + theta := by
    simpa using hproduct
  calc
    (1 + eta) ^ t - 1 = theta := by linarith
    _ ≤ |theta| := le_abs_self theta
    _ ≤ gamma fp t := htheta
    _ = RelativeFFTBound t eta := by
      simp [gamma, RelativeFFTBound, fp, FPModel.exactWithUnitRoundoff]

/-- the absolute DFT perturbation envelope `f(n,u)`, with the
dependence on `u` carried through `eta`. -/
noncomputable def fourierBound (n t : ℕ) (eta : ℝ) : ℝ :=
  Real.sqrt n * RelativeFFTBound t eta

theorem relativeFFTBound_nonneg
    (t : ℕ) (eta : ℝ) (heta : 0 ≤ eta)
    (hvalid : (t : ℝ) * eta < 1) :
    0 ≤ RelativeFFTBound t eta := by
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg t) heta) (by linarith)

theorem fourierBound_nonneg
    (n t : ℕ) (eta : ℝ) (heta : 0 ≤ eta)
    (hvalid : (t : ℝ) * eta < 1) :
    0 ≤ fourierBound n t eta := by
  exact mul_nonneg (Real.sqrt_nonneg _) (relativeFFTBound_nonneg t eta heta hvalid)

end NumStability

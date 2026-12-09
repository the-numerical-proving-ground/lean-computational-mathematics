/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.FFT.Inverse
import ComputationalMathematics.Source.FourierMethods.CirculantSolves.DiagonalSolve

namespace NumStability

open scoped Matrix.Norms.L2Operator

/-!
# Literal four-stage rounded circulant solver

This module composes the actual producers for the four stages of the solve.
These comprise two literal forward radix-2 FFTs, the literal componentwise rounded
complex division, and the conjugated-forward literal inverse FFT.  The only
extra condition is algorithmic nonbreakdown of the computed diagonal.
-/

/-- The actual four-stage rounded computation.  Complex division is total in
the repository model; the nonzero computed-diagonal condition is needed only
for its source perturbation proof. -/
noncomputable def LiteralRoundedCirculantSolve
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (c b : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  let dHat := RoundedRadix2FFTFin fp weight t c
  let gHat := RoundedRadix2FFTFin fp weight t b
  let hHat := roundedDiagonalSolve fp dHat gHat
  RoundedInverseRadix2FFTFin fp weight t hHat

/-- The literal executor's computed eigenvalue vector. -/
noncomputable def LiteralRoundedCirculantEigenvalues
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (c : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  RoundedRadix2FFTFin fp weight t c

/-- The literal executor's computed transformed right-hand side. -/
noncomputable def LiteralRoundedCirculantRhs
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (b : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  RoundedRadix2FFTFin fp weight t b

/-- The literal componentwise scaling result used as inverse-FFT input. -/
noncomputable def LiteralRoundedCirculantScaledRhs
    (fp : FPModel) (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (t : ℕ) (c b : Fin (2 ^ t) → ℂ) : Fin (2 ^ t) → ℂ :=
  roundedDiagonalSolve fp
    (LiteralRoundedCirculantEigenvalues fp weight t c)
    (LiteralRoundedCirculantRhs fp weight t b)

private theorem literalSolver_eta_nonneg
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (mu : ℝ) (hmu : 0 ≤ mu) :
    0 ≤ fourierEta mu (gamma fp 4) := by
  unfold fourierEta
  exact add_nonneg hmu
    (mul_nonneg (gamma_nonneg fp hgamma4)
      (add_nonneg (Real.sqrt_nonneg _) hmu))

private theorem powTwo_inv_le_one (t : ℕ) :
    (((2 ^ t : ℕ) : ℝ)⁻¹) ≤ 1 := by
  have hpos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
  apply (inv_le_one₀ hpos).2
  simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) :
    (1 : ℝ) ≤ 2 ^ t)

/-- The sharp inverse-FFT perturbation budget is no larger than the common
forward budget used by the pre-existing four-stage composition record. -/
theorem literalInversePerturbation_norm_le_forwardBound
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
      fourierBound (2 ^ t) t
        (fourierEta mu (gamma fp 4)) := by
  let eta := fourierEta mu (gamma fp 4)
  let bound := fourierBound (2 ^ t) t eta
  have heta : 0 ≤ eta :=
    literalSolver_eta_nonneg fp hgamma4 mu hmu
  have hbound : 0 ≤ bound :=
    fourierBound_nonneg (2 ^ t) t eta heta hvalid
  calc
    ‖LiteralInversePerturbation fp weight t x‖ ≤
        (((2 ^ t : ℕ) : ℝ)⁻¹) * bound := by
      simpa [eta, bound] using
        literalInversePerturbation_norm_le
          fp hgamma4 weight mu hmu hw t x hvalid
    _ ≤ 1 * bound :=
      mul_le_mul_of_nonneg_right (powTwo_inv_le_one t) hbound
    _ = bound := one_mul _

/-- Every local equation and norm budget in the four-stage rounded solver is
produced from its literal operations.  The hypothesis `hdHat` is precisely the
computed-diagonal nonbreakdown condition needed by complex division. -/
noncomputable def LiteralRoundedCirculantSolveExecution
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (c b : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1)
    (hdHat : ∀ i,
      LiteralRoundedCirculantEigenvalues fp weight t c i ≠ 0) :
    RoundedCirculantSolveExecution
      (fourierDFT (2 ^ t)) (DFTInverse (2 ^ t))
      (InverseDiagonal
        (LiteralRoundedCirculantEigenvalues fp weight t c)) b
      (fourierBound (2 ^ t) t
        (fourierEta mu (gamma fp 4)))
      (Real.sqrt 2 * gamma fp 4) where
  delta2 := LiteralForwardPerturbation fp weight t b
  delta3 := LiteralInversePerturbation fp weight t
    (LiteralRoundedCirculantScaledRhs fp weight t c b)
  E := DiagonalSolvePerturbation fp hgamma4
    (LiteralRoundedCirculantEigenvalues fp weight t c)
    (LiteralRoundedCirculantRhs fp weight t b) hdHat
  gHat := LiteralRoundedCirculantRhs fp weight t b
  hHat := LiteralRoundedCirculantScaledRhs fp weight t c b
  xHat := LiteralRoundedCirculantSolve fp weight t c b
  forward_stage := by
    exact literalForwardFFT_representation
      fp hgamma4 weight mu hmu hw t b
  scaling_stage := by
    exact roundedDiagonalSolve_representation fp hgamma4
      (LiteralRoundedCirculantEigenvalues fp weight t c)
      (LiteralRoundedCirculantRhs fp weight t b) hdHat
  inverse_stage := by
    exact literalInverseFFT_representation fp hgamma4
      weight mu hmu hw t
        (LiteralRoundedCirculantScaledRhs fp weight t c b)
  delta2_bound := literalForwardPerturbation_norm_le
    fp hgamma4 weight mu hmu hw t b hvalid
  delta3_bound := literalInversePerturbation_norm_le_forwardBound
    fp hgamma4 weight mu hmu hw t
      (LiteralRoundedCirculantScaledRhs fp weight t c b) hvalid
  scaling_bound := diagonalSolvePerturbation_norm_le fp hgamma4
    (LiteralRoundedCirculantEigenvalues fp weight t c)
    (LiteralRoundedCirculantRhs fp weight t b) hdHat

/-- End-to-end matrix expression for the literal four-stage
executor.  All three perturbations in the conclusion are the explicit values
constructed above. -/
theorem literalRoundedCirculantSolve_composed
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : ∀ s, RadixTwoBitIndex s → ℂ)
    (mu : ℝ) (hmu : 0 ≤ mu)
    (hw : ∀ s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : ℕ) (c b : Fin (2 ^ t) → ℂ)
    (hvalid : (t : ℝ) * fourierEta mu (gamma fp 4) < 1)
    (hdHat : ∀ i,
      LiteralRoundedCirculantEigenvalues fp weight t c i ≠ 0) :
    let execution := LiteralRoundedCirculantSolveExecution
      fp hgamma4 weight mu hmu hw t c b hvalid hdHat
    LiteralRoundedCirculantSolve fp weight t c b =
      ((DFTInverse (2 ^ t) + execution.delta3) *
        (1 + execution.E) *
        InverseDiagonal
          (LiteralRoundedCirculantEigenvalues fp weight t c) *
        (fourierDFT (2 ^ t) + execution.delta2)).mulVec b := by
  dsimp only
  exact roundedCirculantSolve_composed
    (LiteralRoundedCirculantSolveExecution
      fp hgamma4 weight mu hmu hw t c b hvalid hdHat)

end NumStability

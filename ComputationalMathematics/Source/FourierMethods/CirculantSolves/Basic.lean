/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.FFT.RadixTwo
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Tactic.NoncommRing

namespace NumStability

open scoped Matrix.Norms.L2Operator
open Filter Topology Asymptotics

/-! # Circulant systems

This module connects to Mathlib's exact circulant matrices and
proves the noncommutative matrix rearrangement in. The
floating-point norm estimates and the final first-order `O(u^2)` statement are
kept distinct from this exact algebra.
-/

/-- The circulant `C(c)` used in. -/
def fourierCirculant {n : ℕ} (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.circulant c

/-- The generator is the first column of its circulant matrix. -/
theorem circulant_first_column {n : ℕ}
    (c : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    fourierCirculant c i 0 = c i := by
  change Matrix.circulant c i 0 = c i
  exact Matrix.circulant_col_zero_eq c i

/-- A circulant is uniquely determined by its generator. -/
theorem fourierCirculant_injective {n : ℕ} :
    Function.Injective (fourierCirculant : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) := by
  intro c d h
  exact Matrix.Fin.circulant_injective n (by simpa [fourierCirculant] using h)

/-- Structured perturbations remain circulant. -/
theorem fourierCirculant_add {n : ℕ} (c deltaC : Fin n → ℂ) :
    fourierCirculant (c + deltaC) =
      fourierCirculant c + fourierCirculant deltaC := by
  exact Matrix.circulant_add c deltaC

/-- Products of circulants remain circulant. -/
theorem fourierCirculant_mul {n : ℕ} (c d : Fin n → ℂ) :
    fourierCirculant c * fourierCirculant d =
      fourierCirculant ((fourierCirculant c).mulVec d) := by
  exact Matrix.Fin.circulant_mul c d

/-- Circulants commute, a structural property behind their simultaneous DFT
diagonalization. -/
theorem fourierCirculant_mul_comm {n : ℕ} (c d : Fin n → ℂ) :
    fourierCirculant c * fourierCirculant d =
      fourierCirculant d * fourierCirculant c := by
  exact Matrix.Fin.circulant_mul_comm c d

/-- A DFT entry is a power of the primitive Fourier root. -/
theorem dft_entry_as_root {n : ℕ} (hn : 0 < n) (k j : Fin n) :
    fourierDFT n k j = FourierRoot n ^ (k.val * j.val) := by
  unfold fourierDFT fourierVandermonde
  simp only [Matrix.of_apply]
  rw [FourierRoot_pow n (k.val * j.val) hn]
  congr 2
  norm_num [Nat.cast_mul]
  ring

/-- Fourier characters turn cyclic addition into multiplication. -/
theorem dft_entry_add {n : ℕ} (hn : 0 < n) (k r j : Fin n) :
    fourierDFT n k (r + j) = fourierDFT n k r * fourierDFT n k j := by
  rw [dft_entry_as_root hn, dft_entry_as_root hn,
    dft_entry_as_root hn, ← pow_add]
  apply pow_eq_pow_of_modEq
  · simpa [Fin.val_add, Nat.mul_add] using
      (Nat.ModEq.mul_left k.val (Nat.mod_modEq (r.val + j.val) n))
  · exact FourierRoot_pow_card n hn

/-- The intertwining identity behind the circulant diagonalization on printed
: the DFT of a cyclic convolution is pointwise multiplication by
`F_n c`. -/
theorem dft_mul_circulant {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    fourierDFT n * fourierCirculant c =
      Matrix.diagonal (dFTApply c) * fourierDFT n := by
  letI : NeZero n := ⟨hn.ne'⟩
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  unfold dFTApply
  simp only [Matrix.mulVec, dotProduct, fourierCirculant, Matrix.circulant_apply]
  rw [Finset.sum_mul]
  apply (Fintype.sum_equiv (Equiv.addRight j)
    (fun r : Fin n => fourierDFT n k r * c r * fourierDFT n k j)
    (fun x : Fin n => fourierDFT n k x * c (x - j)) ?_).symm
  intro r
  change fourierDFT n k r * c r * fourierDFT n k j =
    fourierDFT n k (r + j) * c (r + j - j)
  rw [dft_entry_add hn]
  simp
  ring

/-- `F_n C(c) F_n⁻¹` is diagonal and its
diagonal is exactly `F_n c`. -/
theorem circulant_diagonalization {n : ℕ} (hn : 0 < n)
    (c : Fin n → ℂ) :
    fourierDFT n * fourierCirculant c * DFTInverse n =
      Matrix.diagonal (dFTApply c) := by
  rw [dft_mul_circulant hn, Matrix.mul_assoc,
    dft_mul_dftInverse, mul_one]

/-- The eigenvalue vector `d = F_n c` used by the four-stage solver. -/
noncomputable abbrev CirculantEigenvalues {n : ℕ}
    (c : Fin n → ℂ) : Fin n → ℂ :=
  dFTApply c

/-- The exact four-stage circulant solver on:
`d = F_n c`, `g = F_n b`, `h = D⁻¹g`, `x = F_n⁻¹h`. -/
noncomputable def ExactCirculantSolve {n : ℕ}
    (c b : Fin n → ℂ) : Fin n → ℂ :=
  DFTInverseApply
    (fun i => (CirculantEigenvalues c i)⁻¹ * dFTApply b i)

/-- End-to-end exact correctness of the four-stage circulant solver whenever
all Fourier eigenvalues are nonzero. -/
theorem exactCirculantSolve_correct {n : ℕ} (hn : 0 < n)
    (c b : Fin n → ℂ) (hdiag : ∀ i, CirculantEigenvalues c i ≠ 0) :
    (fourierCirculant c).mulVec (ExactCirculantSolve c b) = b := by
  apply_fun dFTApply
  · unfold dFTApply
    rw [Matrix.mulVec_mulVec, dft_mul_circulant hn,
      ← Matrix.mulVec_mulVec]
    funext i
    rw [Matrix.mulVec_diagonal]
    unfold ExactCirculantSolve DFTInverseApply
    rw [Matrix.mulVec_mulVec, dft_mul_dftInverse, Matrix.one_mulVec]
    unfold CirculantEigenvalues
    have hd : dFTApply c i ≠ 0 := hdiag i
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    rfl
  · intro x y h
    unfold dFTApply at h
    have h' := congrArg (DFTInverse n).mulVec h
    simpa only [Matrix.mulVec_mulVec, dftInverse_mul_dft,
      Matrix.one_mulVec] using h'

/-- , abstracted as an exact additive perturbation and
its norm budget.  The chosen matrix norm remains a parameter so the algebra is
not tied to a second, incompatible norm implementation. -/
structure FFTMatrixPerturbation {n : ℕ}
    (exact computed delta : Matrix (Fin n) (Fin n) ℂ)
    (matrixNorm : Matrix (Fin n) (Fin n) ℂ → ℝ) (bound : ℝ) where
  representation : computed = exact + delta
  norm_bound : matrixNorm delta ≤ bound

/-- A concrete nonvacuity witness for the relation: exact execution is the zero
matrix perturbation whenever the advertised budget is nonnegative. -/
theorem exact_witness {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (bound : ℝ) (hbound : 0 ≤ bound) :
    FFTMatrixPerturbation F F 0 norm bound where
  representation := by simp
  norm_bound := by simpa using hbound

/-- The two actual forward FFT stages in the relation, on an explicit matrix
perturbation domain with the spectral norm used by the source. -/
structure RadixTwoExecutionTrace {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (c b : Fin n → ℂ) (bound : ℝ) where
  delta1 : Matrix (Fin n) (Fin n) ℂ
  delta2 : Matrix (Fin n) (Fin n) ℂ
  dHat : Fin n → ℂ
  gHat : Fin n → ℂ
  d_stage : dHat = (F + delta1).mulVec c
  g_stage : gHat = (F + delta2).mulVec b
  delta1_bound : ‖delta1‖ ≤ bound
  delta2_bound : ‖delta2‖ ≤ bound

/-- The explicit execution domain is nonempty; zero perturbations give
the exact two FFT stages. -/
noncomputable def exactExecution {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (c b : Fin n → ℂ)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    RadixTwoExecutionTrace F c b bound where
  delta1 := 0
  delta2 := 0
  dHat := F.mulVec c
  gHat := F.mulVec b
  d_stage := by simp
  g_stage := by simp
  delta1_bound := by simpa using hbound
  delta2_bound := by simpa using hbound

/--  at its honest explicit domain, exposing both computed
vectors, both perturbation matrices, and their budgets. -/
theorem explicitDomain {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ} {c b : Fin n → ℂ} {bound : ℝ}
    (execution : RadixTwoExecutionTrace F c b bound) :
    execution.dHat = (F + execution.delta1).mulVec c ∧
      execution.gHat = (F + execution.delta2).mulVec b ∧
      ‖execution.delta1‖ ≤ bound ∧ ‖execution.delta2‖ ≤ bound :=
  ⟨execution.d_stage, execution.g_stage,
    execution.delta1_bound, execution.delta2_bound⟩

/-- The remaining rounded stages of the four-stage circulant solver.  Each
field is a local executable stage equation or a local perturbation budget;
the composed formula is derived below. -/
structure RoundedCirculantSolveExecution {n : ℕ}
    (F FInv DInv : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (fftBound scalingBound : ℝ) where
  delta2 : Matrix (Fin n) (Fin n) ℂ
  delta3 : Matrix (Fin n) (Fin n) ℂ
  E : Matrix (Fin n) (Fin n) ℂ
  gHat : Fin n → ℂ
  hHat : Fin n → ℂ
  xHat : Fin n → ℂ
  forward_stage : gHat = (F + delta2).mulVec b
  scaling_stage : hHat = ((1 + E) * DInv).mulVec gHat
  inverse_stage : xHat = (FInv + delta3).mulVec hHat
  delta2_bound : ‖delta2‖ ≤ fftBound
  delta3_bound : ‖delta3‖ ≤ fftBound
  scaling_bound : ‖E‖ ≤ scalingBound

/-- The rounded solver contract composes to the exact matrix expression used
as the `xHat` premise in the relation. -/
theorem roundedCirculantSolve_composed {n : ℕ}
    {F FInv DInv : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    {fftBound scalingBound : ℝ}
    (execution : RoundedCirculantSolveExecution
      F FInv DInv b fftBound scalingBound) :
    execution.xHat =
      ((FInv + execution.delta3) * (1 + execution.E) * DInv *
        (F + execution.delta2)).mulVec b := by
  rw [execution.inverse_stage, execution.scaling_stage,
    execution.forward_stage]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  noncomm_ring

/-- Concrete nonvacuity of the rounded four-stage domain: the exact solver is
obtained by setting every local perturbation to zero. -/
noncomputable def ExactCirculantSolveExecution {n : ℕ}
    (F FInv DInv : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (fftBound scalingBound : ℝ) (hfft : 0 ≤ fftBound)
    (hscale : 0 ≤ scalingBound) :
    RoundedCirculantSolveExecution
      F FInv DInv b fftBound scalingBound where
  delta2 := 0
  delta3 := 0
  E := 0
  gHat := F.mulVec b
  hHat := DInv.mulVec (F.mulVec b)
  xHat := FInv.mulVec (DInv.mulVec (F.mulVec b))
  forward_stage := by simp
  scaling_stage := by simp
  inverse_stage := by simp
  delta2_bound := by simpa using hfft
  delta3_bound := by simpa using hfft
  scaling_bound := by simpa using hscale

/-- Local scalar components of the mixed-stability analysis in.
The decomposition separates FFT accumulation, the six first-order scalar
roundings, and the genuinely quadratic remainder. -/
structure MixedStabilityExecutionFamily
    (t : ℕ) (eta : ℝ → ℝ) where
  generatorError : ℝ → ℝ
  rhsError : ℝ → ℝ
  fftContribution : ℝ → ℝ
  scalarContribution : ℝ → ℝ
  remainder : ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  generator_split : ∀ u, 0 < u → u < radius →
    generatorError u ≤ fftContribution u + scalarContribution u + remainder u
  rhs_split : ∀ u, 0 < u → u < radius →
    rhsError u ≤ fftContribution u + scalarContribution u + remainder u
  fft_bound : ∀ u, 0 < u → u < radius →
    fftContribution u ≤ eta u * t
  scalar_bound : ∀ u, 0 < u → u < radius →
    scalarContribution u ≤ 6 * u
  remainder_bigO : remainder =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 2)

/-- 's `eta log₂(n) + 6u + O(u²)` conclusion, derived
from the preceding local execution-family decomposition (`t = log₂ n`). -/
theorem fourier_explicitDomain
    {t : ℕ} {eta : ℝ → ℝ}
    (execution : MixedStabilityExecutionFamily t eta) :
    execution.remainder =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 2) ∧
      ∀ u, 0 < u → u < execution.radius →
        execution.generatorError u ≤ eta u * t + 6 * u + execution.remainder u ∧
        execution.rhsError u ≤ eta u * t + 6 * u + execution.remainder u := by
  refine ⟨execution.remainder_bigO, ?_⟩
  intro u hu hur
  have hg := execution.generator_split u hu hur
  have hb := execution.rhs_split u hu hur
  have hf := execution.fft_bound u hu hur
  have hs := execution.scalar_bound u hu hur
  constructor <;> linarith

/-- Nonvacuity witness for the asymptotic contract: the exact family has zero
mixed perturbations and zero quadratic remainder. -/
def ExactMixedStabilityExecutionFamily (t : ℕ) :
    MixedStabilityExecutionFamily t (fun _ => 0) where
  generatorError := fun _ => 0
  rhsError := fun _ => 0
  fftContribution := fun _ => 0
  scalarContribution := fun _ => 0
  remainder := fun _ => 0
  radius := 1
  radius_pos := by norm_num
  generator_split := by intros; norm_num
  rhs_split := by intros; norm_num
  fft_bound := by intros; norm_num
  scalar_bound := by intro u hu hur; linarith
  remainder_bigO := Asymptotics.isBigO_zero
    (fun u : ℝ => u ^ 2) (nhdsWithin 0 (Set.Ioi 0))

section CirculantInversePerturbationIdentity

variable {n : ℕ}

/-- Exact noncommutative matrix identity underlying.

`FInv` is the inverse DFT, `DInv` the computed inverse diagonal, `EInv` the
inverse diagonal-scaling perturbation, and `QInv` the inverse of
`I + Delta3 F`.  The hypotheses state exactly the inverse identities used in
the printed rearrangement. -/
theorem matrix_identity
    (F FInv D DInv E EInv Delta2 Delta3 QInv : Matrix (Fin n) (Fin n) ℂ)
    (hFFInv : F * FInv = 1) (hFInvF : FInv * F = 1)
    (hDDInv : D * DInv = 1)
    (hEInvE : EInv * (1 + E) = 1)
    (hQInvQ : QInv * (1 + Delta3 * F) = 1) :
    (FInv * D * EInv * F * QInv) *
        ((FInv + Delta3) * (1 + E) * DInv * (F + Delta2)) =
      1 + FInv * Delta2 := by
  have hleft : FInv + Delta3 = (1 + Delta3 * F) * FInv := by
    calc
      FInv + Delta3 = FInv + Delta3 * (F * FInv) := by rw [hFFInv, mul_one]
      _ = (1 + Delta3 * F) * FInv := by noncomm_ring
  have hright : F + Delta2 = F * (1 + FInv * Delta2) := by
    calc
      F + Delta2 = F + (F * FInv) * Delta2 := by rw [hFFInv, one_mul]
      _ = F * (1 + FInv * Delta2) := by noncomm_ring
  rw [hleft, hright]
  calc
    (FInv * D * EInv * F * QInv) *
          ((1 + Delta3 * F) * FInv * (1 + E) * DInv *
            (F * (1 + FInv * Delta2))) =
        FInv * D * EInv * F * (QInv * (1 + Delta3 * F)) *
          FInv * (1 + E) * DInv * F * (1 + FInv * Delta2) := by
            noncomm_ring
    _ = FInv * D * EInv * F * FInv * (1 + E) * DInv * F *
          (1 + FInv * Delta2) := by rw [hQInvQ]; simp
    _ = FInv * D * EInv * (F * FInv) * (1 + E) * DInv * F *
          (1 + FInv * Delta2) := by noncomm_ring
    _ = FInv * D * EInv * (1 + E) * DInv * F *
          (1 + FInv * Delta2) := by rw [hFFInv]; simp
    _ = FInv * D * (EInv * (1 + E)) * DInv * F *
          (1 + FInv * Delta2) := by noncomm_ring
    _ = FInv * D * DInv * F * (1 + FInv * Delta2) := by
          rw [hEInvE]
          simp
    _ = FInv * (D * DInv) * F * (1 + FInv * Delta2) := by noncomm_ring
    _ = FInv * F * (1 + FInv * Delta2) := by rw [hDDInv]; simp
    _ = 1 + FInv * Delta2 := by rw [hFInvF]; simp

/-- Vector-applied form of. -/
theorem circulantSolve_inverse_perturbation_identity
    (F FInv D DInv E EInv Delta2 Delta3 QInv : Matrix (Fin n) (Fin n) ℂ)
    (b xHat : Fin n → ℂ)
    (hFFInv : F * FInv = 1) (hFInvF : FInv * F = 1)
    (hDDInv : D * DInv = 1)
    (hEInvE : EInv * (1 + E) = 1)
    (hQInvQ : QInv * (1 + Delta3 * F) = 1)
    (hxHat : xHat =
      ((FInv + Delta3) * (1 + E) * DInv * (F + Delta2)).mulVec b) :
    (FInv * D * EInv * F * QInv).mulVec xHat =
      (1 + FInv * Delta2).mulVec b := by
  rw [hxHat, Matrix.mulVec_mulVec,
    matrix_identity F FInv D DInv E EInv Delta2 Delta3 QInv
      hFFInv hFInvF hDDInv hEInvE hQInvQ]

end CirculantInversePerturbationIdentity

end NumStability

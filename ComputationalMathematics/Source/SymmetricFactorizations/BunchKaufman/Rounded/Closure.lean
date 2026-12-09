import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.MixedPivot
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Bridge
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Execution
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.TwoByTwoSchurStep

/-!
# BunchKaufmanRoundedClosure

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# And --11.4: rounded closure

This module derives the local block-LDLT backward-error facts for the literal
rounded Bunch--Kaufman execution.  In particular, the two-by-two path uses the
actual selected two-step GEPP solve and its proved backward-error
componentwise backward error.  It never assumes the formally false
coefficient-one absolute coupling from the older `FlMixedPivots` interface.

The honest coupling is

  `|w_i| |c_j| <= (1 + 36 u) |w_i| |E| |w_j|`.

Together with the signed solve residual, this yields a fully
derived local Schur residual with constant 18 in units of `gamma_3`.

Source, --219,
and --11.4.
-/

open scoped BigOperators

namespace NumStability

open SymmetricIndefiniteAnalysis.Mixed
open SymmetricIndefiniteAnalysis.TwoStep

/-! ## The actual selected two-by-two pivot paths -/

/-- Signed leading-block contribution `w_i E w_j^T` at a rounded case-(4)
stage, in the permuted active coordinates. -/
noncomputable def bunchKaufmanPivotPathTwo (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin n) : Real :=
  ∑ p : Fin 2, ∑ q : Fin 2,
    bunchKaufmanFlMultTwo fp A i p *
      bunchKaufmanRoundedActive A
        (embedTwo n p) (embedTwo n q) *
      bunchKaufmanFlMultTwo fp A j q

/-- Absolute leading-block contribution `|w_i| |E| |w_j|`. -/
noncomputable def bunchKaufmanPivotPathTwoAbs (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin n) : Real :=
  ∑ p : Fin 2, ∑ q : Fin 2,
    |bunchKaufmanFlMultTwo fp A i p| *
      |bunchKaufmanRoundedActive A
        (embedTwo n p) (embedTwo n q)| *
      |bunchKaufmanFlMultTwo fp A j q|

/-- Absolute pivot-row path `(|E| |w_j|)_p`. -/
noncomputable def bunchKaufmanPivotRowTwoAbs (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (p : Fin 2) (j : Fin n) : Real :=
  ∑ q : Fin 2,
    |bunchKaufmanRoundedActive A
      (embedTwo n p) (embedTwo n q)| *
      |bunchKaufmanFlMultTwo fp A j q|

/-- Absolute pivot-column path `(|w_i| |E|)_q`. -/
noncomputable def bunchKaufmanPivotColTwoAbs (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i : Fin n) (q : Fin 2) : Real :=
  ∑ p : Fin 2,
    |bunchKaufmanFlMultTwo fp A i p| *
      |bunchKaufmanRoundedActive A
        (embedTwo n p) (embedTwo n q)|

/-- Exact dot product `w_i c_j^T` that the rounded Schur update evaluates. -/
noncomputable def bunchKaufmanTrailingDotTwo (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin n) : Real :=
  ∑ p : Fin 2,
    bunchKaufmanFlMultTwo fp A i p *
      bunchKaufmanRoundedActive A
        j.succ.succ (embedTwo n p)

theorem bunchKaufmanPivotPathTwoAbs_nonneg (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin n) :
    0 <= bunchKaufmanPivotPathTwoAbs fp A i j := by
  unfold bunchKaufmanPivotPathTwoAbs
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

/-! ## Signed residual consequence of -/

/-- Bilinear form of the componentwise residual lemma.  This is the signed
bridge needed by the Schur update: multiplying the row residual by an
arbitrary vector does not introduce a new premise. -/
theorem twoByTwoPivotSolveStable_bilinear_residual
    (u c : Real) (E DeltaE : Fin 2 -> Fin 2 -> Real)
    (x y f : Fin 2 -> Real)
    (hstable : twoByTwoPivotSolveStable u c E DeltaE)
    (heq : forall p : Fin 2,
      ∑ q : Fin 2, (E p q + DeltaE p q) * y q = f p) :
    |(∑ p : Fin 2, ∑ q : Fin 2, x p * E p q * y q) -
        ∑ p : Fin 2, x p * f p| <=
      c * u * twoByTwoAbsBilinear x E y := by
  have hrow := twoByTwoPivotSolveStable_residual
    u c E DeltaE y f hstable heq
  have hrearrange :
      (∑ p : Fin 2, ∑ q : Fin 2, x p * E p q * y q) -
          ∑ p : Fin 2, x p * f p =
        ∑ p : Fin 2, x p * ((∑ q : Fin 2, E p q * y q) - f p) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_sub, Finset.mul_sum]
    apply congrArg (fun z => z - x p * f p)
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hrearrange]
  calc
    |∑ p : Fin 2, x p * ((∑ q : Fin 2, E p q * y q) - f p)| <=
        ∑ p : Fin 2, |x p * ((∑ q : Fin 2, E p q * y q) - f p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : Fin 2, |x p| *
        |(∑ q : Fin 2, E p q * y q) - f p| := by
      apply Finset.sum_congr rfl
      intro p _
      rw [abs_mul]
    _ <= ∑ p : Fin 2, |x p| *
        (c * u * twoByTwoAbsRow E y p) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (hrow p) (abs_nonneg _)
    _ = c * u * twoByTwoAbsBilinear x E y := by
      simp only [twoByTwoAbsRow,
        twoByTwoAbsBilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- The actual selected pivot-row residual, fully produced by the GEPP
tridiagonal solve backward-error certificate. -/
theorem bunchKaufmanPivotRowTwo_residual
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (p : Fin 2) (j : Fin n) :
    |(∑ q : Fin 2,
        bunchKaufmanRoundedActive A
          (embedTwo n p) (embedTwo n q) *
          bunchKaufmanFlMultTwo fp A j q) -
        bunchKaufmanRoundedActive A
          (embedTwo n p) j.succ.succ| <=
      36 * fp.u * bunchKaufmanPivotRowTwoAbs fp A p j := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    bunchKaufmanFlMultTwo_active_certificate
      fp hval9 hsmall9 A hA hbranch hsecond j
  have hres := twoByTwoPivotSolveStable_residual
    fp.u 36
    (fun p q => bunchKaufmanRoundedActive A
      (embedTwo n p) (embedTwo n q))
    DeltaE
      (bunchKaufmanFlMultTwo fp A j)
      (fun p => bunchKaufmanRoundedActive A
        j.succ.succ (embedTwo n p)) hstable heq p
  have hB := bunchKaufmanRoundedActive_symmetric A hA
  rw [hB j.succ.succ (embedTwo n p)] at hres
  simpa [bunchKaufmanPivotRowTwoAbs,
    twoByTwoAbsRow] using hres

/-- The actual selected pivot-column residual.  It is the row residual after
using symmetry of the active pivot block and active matrix. -/
theorem bunchKaufmanPivotColTwo_residual
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i : Fin n) (q : Fin 2) :
    |(∑ p : Fin 2,
        bunchKaufmanFlMultTwo fp A i p *
          bunchKaufmanRoundedActive A
            (embedTwo n p) (embedTwo n q)) -
        bunchKaufmanRoundedActive A
          i.succ.succ (embedTwo n q)| <=
      36 * fp.u * bunchKaufmanPivotColTwoAbs fp A i q := by
  have hrow := bunchKaufmanPivotRowTwo_residual
    fp hval9 hsmall9 A hA hbranch hsecond q i
  have hB := bunchKaufmanRoundedActive_symmetric A hA
  have hsum :
      (∑ p : Fin 2,
        bunchKaufmanFlMultTwo fp A i p *
          bunchKaufmanRoundedActive A
            (embedTwo n p) (embedTwo n q)) =
        ∑ p : Fin 2,
          bunchKaufmanRoundedActive A
            (embedTwo n q) (embedTwo n p) *
            bunchKaufmanFlMultTwo fp A i p := by
    apply Finset.sum_congr rfl
    intro p _
    rw [hB (embedTwo n p) (embedTwo n q)]
    ring
  have hentry :
      bunchKaufmanRoundedActive A
          i.succ.succ (embedTwo n q) =
        bunchKaufmanRoundedActive A
          (embedTwo n q) i.succ.succ :=
    hB i.succ.succ (embedTwo n q)
  have habs :
      bunchKaufmanPivotColTwoAbs fp A i q =
        bunchKaufmanPivotRowTwoAbs fp A q i := by
    unfold bunchKaufmanPivotColTwoAbs
      bunchKaufmanPivotRowTwoAbs
    apply Finset.sum_congr rfl
    intro p _
    rw [hB (embedTwo n p) (embedTwo n q)]
    ring
  rw [hsum, hentry, habs]
  exact hrow

/-- Signed case-(4) Schur coupling derived from the relation: the exact block path
differs from the dot product used by the update by at most
`36 u |w_i| |E| |w_j|`. -/
theorem bunchKaufmanPivotPathTwo_sub_dot_bound
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i j : Fin n) :
    |bunchKaufmanPivotPathTwo fp A i j -
        bunchKaufmanTrailingDotTwo fp A i j| <=
      36 * fp.u * bunchKaufmanPivotPathTwoAbs fp A i j := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    bunchKaufmanFlMultTwo_active_certificate
      fp hval9 hsmall9 A hA hbranch hsecond j
  simpa [bunchKaufmanPivotPathTwo,
    bunchKaufmanTrailingDotTwo,
    bunchKaufmanPivotPathTwoAbs,
    twoByTwoAbsBilinear] using
    (twoByTwoPivotSolveStable_bilinear_residual
      fp.u 36
      (fun p q => bunchKaufmanRoundedActive A
        (embedTwo n p) (embedTwo n q))
      DeltaE
      (bunchKaufmanFlMultTwo fp A i)
      (bunchKaufmanFlMultTwo fp A j)
      (fun p => bunchKaufmanRoundedActive A
        j.succ.succ (embedTwo n p)) hstable heq)

/-! ## Fully derived rounded Schur residual -/

/-- Pure rounding error of the actual case-(4) raw Schur update. -/
theorem bunchKaufmanRawSchurTwo_dot_residual
    (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2)) (i j : Fin n) :
    |bunchKaufmanTrailingDotTwo fp A i j +
        bunchKaufmanRawSchurTwo fp A i j -
        bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| <=
      ((1 + fp.u) ^ 3 - 1) *
        (|bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| +
          ∑ p : Fin 2,
            |bunchKaufmanFlMultTwo fp A i p| *
              |bunchKaufmanRoundedActive A
                j.succ.succ (embedTwo n p)|) := by
  let B := bunchKaufmanRoundedActive A
  let w0 := bunchKaufmanFlMultTwo fp A i 0
  let w1 := bunchKaufmanFlMultTwo fp A i 1
  let c0 := B j.succ.succ 0
  let c1 := B j.succ.succ (Fin.succ 0)
  let b := B i.succ.succ j.succ.succ
  obtain ⟨sigma, hsigma, hsub⟩ :=
    fp.model_sub b
      (fp.fl_add (fp.fl_mul w0 c0) (fp.fl_mul w1 c1))
  obtain ⟨alpha, halpha, hadd⟩ :=
    fp.model_add (fp.fl_mul w0 c0) (fp.fl_mul w1 c1)
  obtain ⟨mu0, hmu0, hmul0⟩ := fp.model_mul w0 c0
  obtain ⟨mu1, hmu1, hmul1⟩ := fp.model_mul w1 c1
  have hround := round_residual_bound fp.u (w0 * c0) (w1 * c1) b
    mu0 mu1 alpha sigma fp.u_nonneg hmu0 hmu1 halpha hsigma
  rw [abs_mul w0 c0, abs_mul w1 c1] at hround
  simp only [bunchKaufmanTrailingDotTwo,
    bunchKaufmanRawSchurTwo, Fin.sum_univ_two,
    embedTwo_zero, embedTwo_one]
  change |(w0 * c0 + w1 * c1) +
      fp.fl_sub b
        (fp.fl_add (fp.fl_mul w0 c0) (fp.fl_mul w1 c1)) - b| <=
    ((1 + fp.u) ^ 3 - 1) *
      (|b| + (|w0| * |c0| + |w1| * |c1|))
  rw [hsub, hadd, hmul0, hmul1]
  simpa [add_assoc] using hround

/-- The honest `(1+36u)` coupling bounds the magnitude entering the rounded
Schur update. -/
theorem bunchKaufmanTrailingDotTwo_abs_input_bound
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i j : Fin n) :
    (∑ p : Fin 2,
        |bunchKaufmanFlMultTwo fp A i p| *
          |bunchKaufmanRoundedActive A
            j.succ.succ (embedTwo n p)|) <=
      (1 + 36 * fp.u) *
        bunchKaufmanPivotPathTwoAbs fp A i j := by
  simpa [bunchKaufmanPivotPathTwoAbs] using
    bunchKaufmanFlMultTwo_active_abs_coupling
      fp hval9 hsmall9 A hA hbranch hsecond i j

/-- Numeric conversion used by the corrected local Schur theorem. -/
theorem thirtySix_u_le_twelve_gamma3
    (fp : FPModel) (hval3 : gammaValid fp 3) :
    36 * fp.u <= 12 * gamma fp 3 := by
  have h := n_mul_u_le_gamma fp 3 hval3
  calc
    36 * fp.u = 12 * ((3 : Real) * fp.u) := by ring
    _ <= 12 * gamma fp 3 := mul_le_mul_of_nonneg_left h (by norm_num)

/-- Under the actual GEPP run radius, the corrected coupling factor is at most
three. -/
theorem one_add_thirtySix_u_le_three
    (fp : FPModel) (hsmall9 : (9 : Real) * fp.u <= 1 / 2) :
    1 + 36 * fp.u <= 3 := by
  nlinarith [fp.u_nonneg]

/-- Fully derived case-(4) raw-Schur residual.  Constant 18 consists of 12
for the signed tridiagonal solve backward-error solve residual and 6 for the three rounded
Schur-update operations after the honest `(1+36u)` coupling. -/
theorem bunchKaufmanRawSchurTwo_residual_bound
    (fp : FPModel) (hval3 : gammaValid fp 3)
    (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i j : Fin n) :
    |bunchKaufmanPivotPathTwo fp A i j +
        bunchKaufmanRawSchurTwo fp A i j -
        bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| <=
      18 * gamma fp 3 *
        (|bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| +
          bunchKaufmanPivotPathTwoAbs fp A i j) := by
  let Babs :=
    |bunchKaufmanRoundedActive A i.succ.succ j.succ.succ|
  let Pabs := bunchKaufmanPivotPathTwoAbs fp A i j
  let Cabs := ∑ p : Fin 2,
    |bunchKaufmanFlMultTwo fp A i p| *
      |bunchKaufmanRoundedActive A j.succ.succ (embedTwo n p)|
  have hP0 : 0 <= Pabs :=
    bunchKaufmanPivotPathTwoAbs_nonneg fp A i j
  have hB0 : 0 <= Babs := abs_nonneg _
  have hBP0 : 0 <= Babs + Pabs := add_nonneg hB0 hP0
  have hsolve := bunchKaufmanPivotPathTwo_sub_dot_bound
    fp hval9 hsmall9 A hA hbranch hsecond i j
  have hround := bunchKaufmanRawSchurTwo_dot_residual fp A i j
  have hC := bunchKaufmanTrailingDotTwo_abs_input_bound
    fp hval9 hsmall9 A hA hbranch hsecond i j
  have huGamma := thirtySix_u_le_twelve_gamma3 fp hval3
  have hcouple := one_add_thirtySix_u_le_three fp hsmall9
  have hgamma0 : 0 <= gamma fp 3 := gamma_nonneg fp hval3
  have hcube := cube_sub_one_le_two_gamma3 fp hval3
  have hcube0 : 0 <= (1 + fp.u) ^ 3 - 1 := by
    nlinarith [fp.u_nonneg, mul_nonneg fp.u_nonneg fp.u_nonneg,
      mul_nonneg (mul_nonneg fp.u_nonneg fp.u_nonneg) fp.u_nonneg]
  have hsolve' :
      |bunchKaufmanPivotPathTwo fp A i j -
          bunchKaufmanTrailingDotTwo fp A i j| <=
        12 * gamma fp 3 * (Babs + Pabs) := by
    calc
      |bunchKaufmanPivotPathTwo fp A i j -
          bunchKaufmanTrailingDotTwo fp A i j| <=
          36 * fp.u * Pabs := hsolve
      _ <= 12 * gamma fp 3 * Pabs :=
        mul_le_mul_of_nonneg_right huGamma hP0
      _ <= 12 * gamma fp 3 * (Babs + Pabs) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hgamma0)
  have hround' :
      |bunchKaufmanTrailingDotTwo fp A i j +
          bunchKaufmanRawSchurTwo fp A i j -
          bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| <=
        6 * gamma fp 3 * (Babs + Pabs) := by
    have hinput : Babs + Cabs <= 3 * (Babs + Pabs) := by
      have hC3 : Cabs <= 3 * Pabs := by
        calc Cabs <= (1 + 36 * fp.u) * Pabs := hC
          _ <= 3 * Pabs := mul_le_mul_of_nonneg_right hcouple hP0
      nlinarith
    calc
      |bunchKaufmanTrailingDotTwo fp A i j +
          bunchKaufmanRawSchurTwo fp A i j -
          bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| <=
          ((1 + fp.u) ^ 3 - 1) * (Babs + Cabs) := hround
      _ <= ((1 + fp.u) ^ 3 - 1) * (3 * (Babs + Pabs)) :=
        mul_le_mul_of_nonneg_left hinput hcube0
      _ <= (2 * gamma fp 3) * (3 * (Babs + Pabs)) :=
        mul_le_mul_of_nonneg_right hcube (mul_nonneg (by norm_num) hBP0)
      _ = 6 * gamma fp 3 * (Babs + Pabs) := by ring
  have hsplit :
      bunchKaufmanPivotPathTwo fp A i j +
          bunchKaufmanRawSchurTwo fp A i j -
          bunchKaufmanRoundedActive A i.succ.succ j.succ.succ =
        (bunchKaufmanPivotPathTwo fp A i j -
          bunchKaufmanTrailingDotTwo fp A i j) +
        (bunchKaufmanTrailingDotTwo fp A i j +
          bunchKaufmanRawSchurTwo fp A i j -
          bunchKaufmanRoundedActive A i.succ.succ j.succ.succ) := by
    ring
  rw [hsplit]
  calc
    |(bunchKaufmanPivotPathTwo fp A i j -
        bunchKaufmanTrailingDotTwo fp A i j) +
      (bunchKaufmanTrailingDotTwo fp A i j +
        bunchKaufmanRawSchurTwo fp A i j -
        bunchKaufmanRoundedActive A i.succ.succ j.succ.succ)| <=
      |bunchKaufmanPivotPathTwo fp A i j -
        bunchKaufmanTrailingDotTwo fp A i j| +
      |bunchKaufmanTrailingDotTwo fp A i j +
        bunchKaufmanRawSchurTwo fp A i j -
        bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| :=
      abs_add_le _ _
    _ <= 12 * gamma fp 3 * (Babs + Pabs) +
        6 * gamma fp 3 * (Babs + Pabs) := add_le_add hsolve' hround'
    _ = 18 * gamma fp 3 * (Babs + Pabs) := by ring

/-! ## Stored symmetry and the one-by-one stages -/

theorem bunchKaufmanPivotPathTwo_symm (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) (i j : Fin n) :
    bunchKaufmanPivotPathTwo fp A i j =
      bunchKaufmanPivotPathTwo fp A j i := by
  have hB := bunchKaufmanRoundedActive_symmetric A hA
  have h01 := hB (embedTwo n (0 : Fin 2)) (embedTwo n (1 : Fin 2))
  simp only [bunchKaufmanPivotPathTwo, Fin.sum_univ_two]
  rw [h01]
  ring

theorem bunchKaufmanPivotPathTwoAbs_symm (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) (i j : Fin n) :
    bunchKaufmanPivotPathTwoAbs fp A i j =
      bunchKaufmanPivotPathTwoAbs fp A j i := by
  have hB := bunchKaufmanRoundedActive_symmetric A hA
  have h01 := hB (embedTwo n (0 : Fin 2)) (embedTwo n (1 : Fin 2))
  simp only [bunchKaufmanPivotPathTwoAbs, Fin.sum_univ_two]
  rw [h01]
  ring

/-- The stored-symmetric case-(4) Schur matrix satisfies the same local
factorization residual as the raw computed triangle. -/
theorem bunchKaufmanRoundedSchurTwo_residual_bound
    (fp : FPModel) (hval3 : gammaValid fp 3)
    (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i j : Fin n) :
    |bunchKaufmanPivotPathTwo fp A i j +
        bunchKaufmanRoundedSchurTwo fp A i j -
        bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| <=
      18 * gamma fp 3 *
        (|bunchKaufmanRoundedActive A i.succ.succ j.succ.succ| +
          bunchKaufmanPivotPathTwoAbs fp A i j) := by
  classical
  by_cases hij : i.val <= j.val
  · simpa [bunchKaufmanRoundedSchurTwo, hij] using
      bunchKaufmanRawSchurTwo_residual_bound
        fp hval3 hval9 hsmall9 A hA hbranch hsecond i j
  · have hji : j.val <= i.val := (Nat.le_total j.val i.val).resolve_right hij
    have h := bunchKaufmanRawSchurTwo_residual_bound
      fp hval3 hval9 hsmall9 A hA hbranch hsecond j i
    rw [bunchKaufmanPivotPathTwo_symm fp A hA j i,
      bunchKaufmanPivotPathTwoAbs_symm fp A hA j i,
      (bunchKaufmanRoundedActive_symmetric A hA)
        j.succ.succ i.succ.succ] at h
    simpa [bunchKaufmanRoundedSchurTwo, hij, hji] using h

/-- Actual rounded scalar multiplier for a selected one-by-one stage in active
coordinates. -/
noncomputable def bunchKaufmanFlMultOne (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i : Fin (n + 1)) : Real :=
  let B := bunchKaufmanRoundedActive A
  fp.fl_div (B i.succ 0) (B 0 0)

noncomputable def bunchKaufmanPivotPathOne (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin (n + 1)) : Real :=
  bunchKaufmanFlMultOne fp A i *
    bunchKaufmanRoundedActive A 0 0 *
    bunchKaufmanFlMultOne fp A j

noncomputable def bunchKaufmanPivotPathOneAbs (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin (n + 1)) : Real :=
  |bunchKaufmanFlMultOne fp A i| *
    |bunchKaufmanRoundedActive A 0 0| *
    |bunchKaufmanFlMultOne fp A j|

noncomputable def bunchKaufmanRawSchurOne (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2)) :
    RoundedBunchKaufmanMatrix (n + 1) :=
  flSchurCompl (n + 1) fp (bunchKaufmanRoundedActive A)

theorem bunchKaufmanFlMultOne_row_residual
    (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hpivot : bunchKaufmanRoundedActive A 0 0 ≠ 0)
    (j : Fin (n + 1)) :
    |bunchKaufmanRoundedActive A 0 0 *
        bunchKaufmanFlMultOne fp A j -
      bunchKaufmanRoundedActive A 0 j.succ| <=
      fp.u * |bunchKaufmanRoundedActive A 0 j.succ| := by
  let B := bunchKaufmanRoundedActive A
  have hB := bunchKaufmanRoundedActive_symmetric A hA
  obtain ⟨delta, hdelta, hdiv⟩ := fp.model_div (B j.succ 0) (B 0 0) hpivot
  have hB' : B j.succ 0 = B 0 j.succ := hB j.succ 0
  have heq : B 0 0 * (B j.succ 0 / B 0 0 * (1 + delta)) - B 0 j.succ =
      B 0 j.succ * delta := by
    rw [hB']
    calc
      B 0 0 * (B 0 j.succ / B 0 0 * (1 + delta)) - B 0 j.succ =
          (B 0 j.succ / B 0 0 * B 0 0) * (1 + delta) - B 0 j.succ := by ring
      _ = B 0 j.succ * (1 + delta) - B 0 j.succ := by
        rw [div_mul_cancel₀ _ hpivot]
      _ = B 0 j.succ * delta := by ring
  change |B 0 0 * fp.fl_div (B j.succ 0) (B 0 0) - B 0 j.succ| <=
    fp.u * |B 0 j.succ|
  rw [hdiv, heq, abs_mul]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left hdelta (abs_nonneg (B 0 j.succ)))

theorem bunchKaufmanFlMultOne_col_residual
    (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hpivot : bunchKaufmanRoundedActive A 0 0 ≠ 0)
    (i : Fin (n + 1)) :
    |bunchKaufmanFlMultOne fp A i *
        bunchKaufmanRoundedActive A 0 0 -
      bunchKaufmanRoundedActive A i.succ 0| <=
      fp.u * |bunchKaufmanRoundedActive A i.succ 0| := by
  let B := bunchKaufmanRoundedActive A
  obtain ⟨delta, hdelta, hdiv⟩ := fp.model_div (B i.succ 0) (B 0 0) hpivot
  have heq : B i.succ 0 / B 0 0 * (1 + delta) * B 0 0 - B i.succ 0 =
      B i.succ 0 * delta := by
    calc
      B i.succ 0 / B 0 0 * (1 + delta) * B 0 0 - B i.succ 0 =
          (B i.succ 0 / B 0 0 * B 0 0) * (1 + delta) - B i.succ 0 := by ring
      _ = B i.succ 0 * (1 + delta) - B i.succ 0 := by
        rw [div_mul_cancel₀ _ hpivot]
      _ = B i.succ 0 * delta := by ring
  change |fp.fl_div (B i.succ 0) (B 0 0) * B 0 0 - B i.succ 0| <=
    fp.u * |B i.succ 0|
  rw [hdiv, heq, abs_mul]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left hdelta (abs_nonneg (B i.succ 0)))

/-- Finite-precision correction to the scalar absolute coupling. -/
theorem bunchKaufmanFlMultOne_abs_coupling
    (fp : FPModel) (hsmall9 : (9 : Real) * fp.u <= 1 / 2)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hpivot : bunchKaufmanRoundedActive A 0 0 ≠ 0)
    (j : Fin (n + 1)) :
    |bunchKaufmanRoundedActive A 0 j.succ| <=
      2 * |bunchKaufmanRoundedActive A 0 0| *
        |bunchKaufmanFlMultOne fp A j| := by
  have hres := bunchKaufmanFlMultOne_row_residual
    fp A hA hpivot j
  have htri :
      |bunchKaufmanRoundedActive A 0 j.succ| <=
        |bunchKaufmanRoundedActive A 0 0 *
          bunchKaufmanFlMultOne fp A j| +
        |bunchKaufmanRoundedActive A 0 0 *
          bunchKaufmanFlMultOne fp A j -
          bunchKaufmanRoundedActive A 0 j.succ| := by
    calc
      |bunchKaufmanRoundedActive A 0 j.succ| =
          |bunchKaufmanRoundedActive A 0 0 *
              bunchKaufmanFlMultOne fp A j -
            (bunchKaufmanRoundedActive A 0 0 *
              bunchKaufmanFlMultOne fp A j -
              bunchKaufmanRoundedActive A 0 j.succ)| := by
            congr 1
            ring
      _ <= |bunchKaufmanRoundedActive A 0 0 *
              bunchKaufmanFlMultOne fp A j| +
            |bunchKaufmanRoundedActive A 0 0 *
              bunchKaufmanFlMultOne fp A j -
              bunchKaufmanRoundedActive A 0 j.succ| :=
          abs_sub _ _
  rw [abs_mul] at htri
  have hu : fp.u <= 1 / 18 := by nlinarith [fp.u_nonneg]
  nlinarith [abs_nonneg (bunchKaufmanRoundedActive A 0 j.succ),
    mul_nonneg (abs_nonneg (bunchKaufmanRoundedActive A 0 0))
      (abs_nonneg (bunchKaufmanFlMultOne fp A j))]

theorem bunchKaufmanRawSchurOne_dot_residual
    (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin (n + 1)) :
    |bunchKaufmanFlMultOne fp A i *
        bunchKaufmanRoundedActive A 0 j.succ +
      bunchKaufmanRawSchurOne fp A i j -
        bunchKaufmanRoundedActive A i.succ j.succ| <=
      ((1 + fp.u) ^ 3 - 1) *
        (|bunchKaufmanRoundedActive A i.succ j.succ| +
          |bunchKaufmanFlMultOne fp A i| *
            |bunchKaufmanRoundedActive A 0 j.succ|) := by
  let B := bunchKaufmanRoundedActive A
  let w := bunchKaufmanFlMultOne fp A i
  let c := B 0 j.succ
  let b := B i.succ j.succ
  obtain ⟨sigma, hsigma, hsub⟩ := fp.model_sub b (fp.fl_mul w c)
  obtain ⟨mu, hmu, hmul⟩ := fp.model_mul w c
  have hround := round_residual_bound fp.u (w * c) 0 b mu 0 0 sigma
    fp.u_nonneg hmu (by simpa using fp.u_nonneg) (by simpa using fp.u_nonneg) hsigma
  rw [abs_mul w c, abs_zero, add_zero] at hround
  change |w * c + fp.fl_sub b (fp.fl_mul w c) - b| <=
    ((1 + fp.u) ^ 3 - 1) * (|b| + |w| * |c|)
  rw [hsub, hmul]
  simpa [add_assoc] using hround

/-- Fully derived one-by-one raw-Schur residual, with the computed scalar
division coupling kept honest. -/
theorem bunchKaufmanRawSchurOne_residual_bound
    (fp : FPModel) (hval3 : gammaValid fp 3)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hpivot : bunchKaufmanRoundedActive A 0 0 ≠ 0)
    (i j : Fin (n + 1)) :
    |bunchKaufmanPivotPathOne fp A i j +
        bunchKaufmanRawSchurOne fp A i j -
        bunchKaufmanRoundedActive A i.succ j.succ| <=
      5 * gamma fp 3 *
        (|bunchKaufmanRoundedActive A i.succ j.succ| +
          bunchKaufmanPivotPathOneAbs fp A i j) := by
  let Babs := |bunchKaufmanRoundedActive A i.succ j.succ|
  let Pabs := bunchKaufmanPivotPathOneAbs fp A i j
  let Cabs := |bunchKaufmanFlMultOne fp A i| *
    |bunchKaufmanRoundedActive A 0 j.succ|
  have hP0 : 0 <= Pabs := by
    unfold Pabs bunchKaufmanPivotPathOneAbs
    positivity
  have hB0 : 0 <= Babs := abs_nonneg _
  have hgamma0 : 0 <= gamma fp 3 := gamma_nonneg fp hval3
  have hcouple0 := bunchKaufmanFlMultOne_abs_coupling
    fp hsmall9 A hA hpivot j
  have hcouple : Cabs <= 2 * Pabs := by
    unfold Cabs Pabs bunchKaufmanPivotPathOneAbs
    calc
      |bunchKaufmanFlMultOne fp A i| *
          |bunchKaufmanRoundedActive A 0 j.succ| <=
        |bunchKaufmanFlMultOne fp A i| *
          (2 * |bunchKaufmanRoundedActive A 0 0| *
            |bunchKaufmanFlMultOne fp A j|) :=
          mul_le_mul_of_nonneg_left hcouple0 (abs_nonneg _)
      _ = 2 * (|bunchKaufmanFlMultOne fp A i| *
          |bunchKaufmanRoundedActive A 0 0| *
          |bunchKaufmanFlMultOne fp A j|) := by ring
  have hrow := bunchKaufmanFlMultOne_row_residual
    fp A hA hpivot j
  have hsolve :
      |bunchKaufmanPivotPathOne fp A i j -
        bunchKaufmanFlMultOne fp A i *
          bunchKaufmanRoundedActive A 0 j.succ| <=
        gamma fp 3 * Pabs := by
    have hmul := mul_le_mul_of_nonneg_left hrow
      (abs_nonneg (bunchKaufmanFlMultOne fp A i))
    have h3u := n_mul_u_le_gamma fp 3 hval3
    have h2u : 2 * fp.u <= gamma fp 3 := by
      calc
        2 * fp.u <= 3 * fp.u :=
          mul_le_mul_of_nonneg_right (by norm_num) fp.u_nonneg
        _ <= gamma fp 3 := by simpa using h3u
    have hraw :
        |bunchKaufmanPivotPathOne fp A i j -
          bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ| <=
          fp.u * Cabs := by
      unfold bunchKaufmanPivotPathOne Cabs
      have heq :
          bunchKaufmanFlMultOne fp A i *
                bunchKaufmanRoundedActive A 0 0 *
                bunchKaufmanFlMultOne fp A j -
              bunchKaufmanFlMultOne fp A i *
                bunchKaufmanRoundedActive A 0 j.succ =
            bunchKaufmanFlMultOne fp A i *
              (bunchKaufmanRoundedActive A 0 0 *
                bunchKaufmanFlMultOne fp A j -
                bunchKaufmanRoundedActive A 0 j.succ) := by ring
      rw [heq, abs_mul]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    calc
      |bunchKaufmanPivotPathOne fp A i j -
          bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ| <=
          fp.u * Cabs := hraw
      _ <= fp.u * (2 * Pabs) := mul_le_mul_of_nonneg_left hcouple fp.u_nonneg
      _ = (2 * fp.u) * Pabs := by ring
      _ <= gamma fp 3 * Pabs := mul_le_mul_of_nonneg_right h2u hP0
  have hround := bunchKaufmanRawSchurOne_dot_residual fp A i j
  have hcube := cube_sub_one_le_two_gamma3 fp hval3
  have hcube0 : 0 <= (1 + fp.u) ^ 3 - 1 := by
    nlinarith [fp.u_nonneg, mul_nonneg fp.u_nonneg fp.u_nonneg,
      mul_nonneg (mul_nonneg fp.u_nonneg fp.u_nonneg) fp.u_nonneg]
  have hround' :
      |bunchKaufmanFlMultOne fp A i *
          bunchKaufmanRoundedActive A 0 j.succ +
        bunchKaufmanRawSchurOne fp A i j -
          bunchKaufmanRoundedActive A i.succ j.succ| <=
        4 * gamma fp 3 * (Babs + Pabs) := by
    have hinput : Babs + Cabs <= 2 * (Babs + Pabs) := by nlinarith
    calc
      |bunchKaufmanFlMultOne fp A i *
          bunchKaufmanRoundedActive A 0 j.succ +
        bunchKaufmanRawSchurOne fp A i j -
          bunchKaufmanRoundedActive A i.succ j.succ| <=
          ((1 + fp.u) ^ 3 - 1) * (Babs + Cabs) := hround
      _ <= ((1 + fp.u) ^ 3 - 1) * (2 * (Babs + Pabs)) :=
        mul_le_mul_of_nonneg_left hinput hcube0
      _ <= (2 * gamma fp 3) * (2 * (Babs + Pabs)) :=
        mul_le_mul_of_nonneg_right hcube
          (mul_nonneg (by norm_num) (add_nonneg hB0 hP0))
      _ = 4 * gamma fp 3 * (Babs + Pabs) := by ring
  have hsplit :
      bunchKaufmanPivotPathOne fp A i j +
          bunchKaufmanRawSchurOne fp A i j -
          bunchKaufmanRoundedActive A i.succ j.succ =
        (bunchKaufmanPivotPathOne fp A i j -
          bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ) +
        (bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ +
          bunchKaufmanRawSchurOne fp A i j -
          bunchKaufmanRoundedActive A i.succ j.succ) := by ring
  rw [hsplit]
  calc
    |_ + _| <=
        |bunchKaufmanPivotPathOne fp A i j -
          bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ| +
        |bunchKaufmanFlMultOne fp A i *
            bunchKaufmanRoundedActive A 0 j.succ +
          bunchKaufmanRawSchurOne fp A i j -
          bunchKaufmanRoundedActive A i.succ j.succ| := abs_add_le _ _
    _ <= gamma fp 3 * Pabs + 4 * gamma fp 3 * (Babs + Pabs) :=
      add_le_add hsolve hround'
    _ <= 5 * gamma fp 3 * (Babs + Pabs) := by
      nlinarith [mul_nonneg hgamma0 hB0]

theorem bunchKaufmanPivotPathOne_symm (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin (n + 1)) :
    bunchKaufmanPivotPathOne fp A i j =
      bunchKaufmanPivotPathOne fp A j i := by
  unfold bunchKaufmanPivotPathOne
  ring

theorem bunchKaufmanPivotPathOneAbs_symm (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
    (i j : Fin (n + 1)) :
    bunchKaufmanPivotPathOneAbs fp A i j =
      bunchKaufmanPivotPathOneAbs fp A j i := by
  unfold bunchKaufmanPivotPathOneAbs
  ring

theorem bunchKaufmanRoundedSchurOne_residual_bound
    (fp : FPModel) (hval3 : gammaValid fp 3)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hpivot : bunchKaufmanRoundedActive A 0 0 ≠ 0)
    (i j : Fin (n + 1)) :
    |bunchKaufmanPivotPathOne fp A i j +
        flStoredSymSchurCompl (n + 1) fp
          (bunchKaufmanRoundedActive A) i j -
        bunchKaufmanRoundedActive A i.succ j.succ| <=
      5 * gamma fp 3 *
        (|bunchKaufmanRoundedActive A i.succ j.succ| +
          bunchKaufmanPivotPathOneAbs fp A i j) := by
  classical
  by_cases hij : i.val <= j.val
  · simpa [flStoredSymSchurCompl, hij,
      bunchKaufmanRawSchurOne] using
      bunchKaufmanRawSchurOne_residual_bound
        fp hval3 hsmall9 A hA hpivot i j
  · have hji : j.val <= i.val := (Nat.le_total j.val i.val).resolve_right hij
    have h := bunchKaufmanRawSchurOne_residual_bound
      fp hval3 hsmall9 A hA hpivot j i
    rw [bunchKaufmanPivotPathOne_symm fp A j i,
      bunchKaufmanPivotPathOneAbs_symm fp A j i,
      (bunchKaufmanRoundedActive_symmetric A hA) j.succ i.succ] at h
    simpa [flStoredSymSchurCompl, hij, hji,
      bunchKaufmanRawSchurOne] using h

end NumStability

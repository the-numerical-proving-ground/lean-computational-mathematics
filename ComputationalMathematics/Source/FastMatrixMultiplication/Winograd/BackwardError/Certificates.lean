/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ErrorRelations
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.RecursiveMatrix

namespace NumStability

/-!
# Recursive error certificates

This module packages simultaneous recursive error and computed-norm bounds
and proves their preservation by rounded addition, subtraction, and recursive
products for the Winograd-Strassen analysis.
-/

/-- A simultaneously certified error radius and computed max-entry norm. -/
structure RecursiveCertificate (r depth : ℕ)
    (X Xhat : RecursiveMatrixProductType r depth) (error norm : ℝ) : Prop where
  error_le : RecursiveErrorLe r depth X Xhat error
  norm_le : RecursiveMaxNormLe r depth Xhat norm

theorem recursiveCertificate_refl (r depth : ℕ)
    (X : RecursiveMatrixProductType r depth) (x : ℝ)
    (hX : RecursiveMaxNormLe r depth X x) :
    RecursiveCertificate r depth X X 0 x :=
  ⟨recursiveErrorLe_refl r depth X, hX⟩

/-- Certificate composition for one rounded addition. -/
theorem recursiveCertificate_flAdd
    (fp : FPModel) (r depth : ℕ)
    (X Xhat Y Yhat : RecursiveMatrixProductType r depth)
    (ex nx ey ny : ℝ)
    (hnx : 0 ≤ nx) (hny : 0 ≤ ny)
    (hX : RecursiveCertificate r depth X Xhat ex nx)
    (hY : RecursiveCertificate r depth Y Yhat ey ny) :
    RecursiveCertificate r depth (X + Y)
      (RecursiveFlAdd fp r depth Xhat Yhat)
      (ex + ey + fp.u * (nx + ny)) ((1 + fp.u) * (nx + ny)) := by
  have hlocal := recursiveFlAdd_error fp r depth
    Xhat Yhat nx ny hnx hny hX.norm_le hY.norm_le
  have hinput := recursiveErrorLe_add r depth
    X Xhat Y Yhat hX.error_le hY.error_le
  refine ⟨?_, recursiveFlAdd_norm fp r depth
    Xhat Yhat nx ny hnx hny hX.norm_le hY.norm_le⟩
  have h := recursiveErrorLe_trans r depth _ _ _ hinput hlocal
  exact recursiveErrorLe_mono r depth _ _ h (by ring_nf; linarith)

/-- Certificate composition for one rounded subtraction. -/
theorem recursiveCertificate_flSub
    (fp : FPModel) (r depth : ℕ)
    (X Xhat Y Yhat : RecursiveMatrixProductType r depth)
    (ex nx ey ny : ℝ)
    (hnx : 0 ≤ nx) (hny : 0 ≤ ny)
    (hX : RecursiveCertificate r depth X Xhat ex nx)
    (hY : RecursiveCertificate r depth Y Yhat ey ny) :
    RecursiveCertificate r depth (X - Y)
      (RecursiveFlSub fp r depth Xhat Yhat)
      (ex + ey + fp.u * (nx + ny)) ((1 + fp.u) * (nx + ny)) := by
  have hlocal := recursiveFlSub_error fp r depth
    Xhat Yhat nx ny hnx hny hX.norm_le hY.norm_le
  have hinput := recursiveErrorLe_sub r depth
    X Xhat Y Yhat hX.error_le hY.error_le
  refine ⟨?_, recursiveFlSub_norm fp r depth
    Xhat Yhat nx ny hnx hny hX.norm_le hY.norm_le⟩
  have h := recursiveErrorLe_trans r depth _ _ _ hinput hlocal
  exact recursiveErrorLe_mono r depth _ _ h (by ring_nf; linarith)

/-- Feed two prepared-input certificates through a recursively rounded
product whose normalized recursive error coefficient is `e`. -/
theorem recursiveCertificate_product
    (r depth : ℕ)
    (X Xhat Y Yhat P : RecursiveMatrixProductType r depth)
    (xExact yExact ex nx ey ny e : ℝ)
    (_hxExact : 0 ≤ xExact) (hyExact : 0 ≤ yExact)
    (hex : 0 ≤ ex) (hnx : 0 ≤ nx) (hey : 0 ≤ ey) (hny : 0 ≤ ny)
    (_he : 0 ≤ e)
    (_hXexact : RecursiveMaxNormLe r depth X xExact)
    (hYexact : RecursiveMaxNormLe r depth Y yExact)
    (hX : RecursiveCertificate r depth X Xhat ex nx)
    (hY : RecursiveCertificate r depth Y Yhat ey ny)
    (hRec : RecursiveErrorLe r depth (Xhat * Yhat) P
      (e * nx * ny)) :
    let m : ℝ := (2 ^ (r + depth) : ℕ)
    RecursiveCertificate r depth (X * Y) P
      (m * ex * yExact + m * nx * ey + e * nx * ny)
      ((m + e) * nx * ny) := by
  dsimp only
  let m : ℝ := (2 ^ (r + depth) : ℕ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hinputComputed := recursiveErrorLe_mul r depth
    X Xhat Y Yhat nx yExact ex ey hnx hyExact hex hey
    hX.norm_le hYexact
    (recursiveErrorLe_symm r depth _ _ hX.error_le)
    (recursiveErrorLe_symm r depth _ _ hY.error_le)
  have hinput := recursiveErrorLe_symm r depth _ _ hinputComputed
  have herrRaw := recursiveErrorLe_trans r depth _ _ _ hinput hRec
  have hprodNorm := recursiveMaxNormLe_mul r depth
    Xhat Yhat nx ny hnx hny hX.norm_le hY.norm_le
  have houtNorm := recursiveMaxNormLe_of_error r depth
    (Xhat * Yhat) P hprodNorm hRec
  constructor
  · exact recursiveErrorLe_mono r depth _ _ herrRaw (by
      ring_nf
      linarith)
  · convert houtNorm using 1; dsimp [m]; ring

end NumStability

/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.CirculantSolves.Basic

namespace NumStability

open scoped Matrix.Norms.L2Operator

/-!
# Literal rounded stages for the circulant solver

This file supplies producers for the rounded stages that are deliberately not
fields of the abstract contracts in the related development. In particular, the
diagonal solve below is the componentwise complex-division executor,
and its perturbation matrix is constructed from the primitive relative-error
theorem rather than assumed.
-/

/-- Literal rounded diagonal solve used in step (3) on. -/
noncomputable def roundedDiagonalSolve (fp : FPModel) {n : ℕ}
    (d g : Fin n → ℂ) : Fin n → ℂ :=
  fun i => fl_complexDiv fp (g i) (d i)

/-- The relative-error coefficient selected from the proved complex-division
model at one diagonal entry. -/
noncomputable def DiagonalSolveRelativeError
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) (i : Fin n) : ℂ :=
  Classical.choose (fl_complexDiv_rel_error_model fp hgamma4 (g i) (d i) (hd i))

/-- The selected scalar coefficient has the `sqrt(2) gamma_4`
bound and represents the literal computed quotient. -/
theorem diagonalSolveRelativeError_spec
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) (i : Fin n) :
    ‖DiagonalSolveRelativeError fp hgamma4 d g hd i‖ ≤
        Real.sqrt 2 * gamma fp 4 ∧
      roundedDiagonalSolve fp d g i =
        (g i / d i) *
          (1 + DiagonalSolveRelativeError fp hgamma4 d g hd i) := by
  exact Classical.choose_spec
    (fl_complexDiv_rel_error_model fp hgamma4 (g i) (d i) (hd i))

/-- Diagonal perturbation matrix produced by the literal componentwise solve. -/
noncomputable def DiagonalSolvePerturbation
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (DiagonalSolveRelativeError fp hgamma4 d g hd)

/-- Exact inverse diagonal in the four-stage solver. -/
noncomputable def InverseDiagonal {n : ℕ}
    (d : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (d i)⁻¹)

/-- The literal rounded diagonal solve has exactly the `(I+E)D⁻¹g` form used
between the relation. -/
theorem roundedDiagonalSolve_representation
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    roundedDiagonalSolve fp d g =
      ((1 + DiagonalSolvePerturbation fp hgamma4 d g hd) *
        InverseDiagonal d).mulVec g := by
  funext i
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply]
  unfold DiagonalSolvePerturbation InverseDiagonal
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]
  rw [(diagonalSolveRelativeError_spec fp hgamma4 d g hd i).2]
  ring

/-- The produced diagonal perturbation has the spectral-norm budget printed
after the relation. -/
theorem diagonalSolvePerturbation_norm_le
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    ‖DiagonalSolvePerturbation fp hgamma4 d g hd‖ ≤
      Real.sqrt 2 * gamma fp 4 := by
  rw [DiagonalSolvePerturbation, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (gamma_nonneg fp hgamma4))).2
  intro i
  exact (diagonalSolveRelativeError_spec fp hgamma4 d g hd i).1

/-- Producer form of the complete rounded diagonal-scaling line: both its
matrix equation and its norm bound are consequences of the literal executor. -/
theorem roundedDiagonalSolve_exists_perturbation
    (fp : FPModel) (hgamma4 : gammaValid fp 4) {n : ℕ}
    (d g : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    ∃ E : Matrix (Fin n) (Fin n) ℂ,
      roundedDiagonalSolve fp d g =
          ((1 + E) * InverseDiagonal d).mulVec g ∧
        ‖E‖ ≤ Real.sqrt 2 * gamma fp 4 := by
  exact ⟨DiagonalSolvePerturbation fp hgamma4 d g hd,
    roundedDiagonalSolve_representation fp hgamma4 d g hd,
    diagonalSolvePerturbation_norm_le fp hgamma4 d g hd⟩

end NumStability

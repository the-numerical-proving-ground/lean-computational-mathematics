import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixInversion.Determinants.HymanFactorization.HymanBlockFactorization.MatrixInversion
import ComputationalMathematics.Source.MatrixInversion.Determinants.HymanFormula.HymanDeterminant.MatrixInversion

/-!
# HymanDeterminant MatrixInversion

Canonical destination for material split out of
`NumStability.Algorithms.MatrixInversion` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/--
    exact determinant hinge used in the Hyman backward-error proof.  If `T`
    is upper triangular, `DeltaT` has zero diagonal, and the componentwise
    bound `|DeltaT| <= gamma |T|` holds, then the bound forces `DeltaT` to
    have zero entries below the diagonal, so `T + DeltaT` has the same
    triangular determinant product as `T`. -/
theorem det_upper_add_zero_diag_of_abs_bound {n : ℕ}
    (T DeltaT : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (hTupper : T.BlockTriangular id)
    (hDeltaDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaBound : ∀ i j : Fin n, |DeltaT i j| ≤ gamma * |T i j|) :
    Matrix.det (T + DeltaT) = Matrix.det T := by
  have hDeltaLower : ∀ i j : Fin n, j < i → DeltaT i j = 0 := by
    intro i j hji
    have hTij : T i j = 0 := hTupper hji
    have hbound := hDeltaBound i j
    rw [hTij, abs_zero, mul_zero] at hbound
    exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))
  have hUpperSum : (T + DeltaT).BlockTriangular id := by
    intro i j hji
    simp [Matrix.add_apply, hTupper hji, hDeltaLower i j hji]
  rw [Matrix.det_of_upperTriangular hUpperSum, Matrix.det_of_upperTriangular hTupper]
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.add_apply, hDeltaDiag i]

/--
    exact Hyman determinant wrapper after perturbing the triangular solve
    block.  The determinant-invariance hinge above keeps the factor `det T`
    even though the Hyman block uses `T + DeltaT` and its inverse certificate. -/
theorem hyman_det_cyclic_block_of_upper_add_zero_diag
    {n : ℕ}
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gamma : ℝ)
    (hTupper : T.BlockTriangular id)
    (hDeltaDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaBound : ∀ i j : Fin n, |DeltaT i j| ≤ gamma * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    Matrix.det (matrixInverseHymanBlockMatrix (T + DeltaT) y h η) =
      Matrix.det T * hymanSchur h y TpertInv η := by
  rw [hyman_det_cyclic_block
    (T + DeltaT) TpertInv y h η hTpertInv]
  rw [det_upper_add_zero_diag_of_abs_bound
    T DeltaT gamma hTupper hDeltaDiag hDeltaBound]

/--
    original-matrix Hyman determinant wrapper after perturbing the triangular
    solve block.  This combines the perturbed cyclic-block determinant formula
    with the signed row-permutation wrapper for the original Hessenberg matrix. -/
theorem hyman_det_original_of_upper_add_zero_diag
    {n : ℕ}
    (H : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gamma : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hH :
      matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
        Matrix.submatrix H σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaBound : ∀ i j : Fin n, |DeltaT i j| ≤ gamma * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    Matrix.det H =
      (Equiv.Perm.sign σ : ℝ) *
        Matrix.det T * hymanSchur h y TpertInv η := by
  have horig :=
    hyman_det_original_of_row_permutation
      H (T + DeltaT) TpertInv y h η σ hH hTpertInv
  have hdet :
      Matrix.det (T + DeltaT) = Matrix.det T :=
    det_upper_add_zero_diag_of_abs_bound
      T DeltaT gamma hTupper hDeltaDiag hDeltaBound
  simpa [hdet] using horig

/--
    absolute-value form of the perturbed original-matrix Hyman determinant
    wrapper.  The row-permutation sign disappears from the magnitude bound. -/
theorem abs_det_original_of_upper_add_zero_diag
    {n : ℕ}
    (H : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gamma : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hH :
      matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
        Matrix.submatrix H σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaBound : ∀ i j : Fin n, |DeltaT i j| ≤ gamma * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    |Matrix.det H| =
      |Matrix.det T| * |hymanSchur h y TpertInv η| := by
  have hdet :=
    hyman_det_original_of_upper_add_zero_diag
      H T DeltaT TpertInv y h η gamma σ hH hTupper hDeltaDiag hDeltaBound
      hTpertInv
  have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
      simp [hsign]
  rw [hdet, abs_mul, abs_mul, hsign_abs, one_mul]

/--
    packaged original-matrix backward-error target for Hyman's method.  Once a
    later floating-point analysis supplies a componentwise-bounded `DeltaH`
    whose permuted block is the perturbed Hyman block, the exact determinant
    statement follows from the determinant wrappers above. -/
theorem exists_deltaH_det_original_of_upper_add_zero_diag
    {n : ℕ}
    (H : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gammaT gammaH : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hDeltaHCert :
      ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
        (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
        matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
          Matrix.submatrix (H + DeltaH) σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaTDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaTBound : ∀ i j : Fin n, |DeltaT i j| ≤ gammaT * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
      Matrix.det (H + DeltaH) =
        (Equiv.Perm.sign σ : ℝ) *
          Matrix.det T * hymanSchur h y TpertInv η := by
  rcases hDeltaHCert with ⟨DeltaH, hDeltaHBound, hBlock⟩
  refine ⟨DeltaH, hDeltaHBound, ?_⟩
  exact
    hyman_det_original_of_upper_add_zero_diag
      (H + DeltaH) T DeltaT TpertInv y h η gammaT σ
      hBlock hTupper hDeltaTDiag hDeltaTBound hTpertInv

/--  absolute-value backward-error target for Hyman's method.
    This is the existential `DeltaH` companion to the signed determinant
    package above. -/
theorem exists_deltaH_abs_det_original_of_upper_add_zero_diag
    {n : ℕ}
    (H : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gammaT gammaH : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hDeltaHCert :
      ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
        (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
        matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
          Matrix.submatrix (H + DeltaH) σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaTDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaTBound : ∀ i j : Fin n, |DeltaT i j| ≤ gammaT * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
      |Matrix.det (H + DeltaH)| =
        |Matrix.det T| * |hymanSchur h y TpertInv η| := by
  rcases
    exists_deltaH_det_original_of_upper_add_zero_diag
      H T DeltaT TpertInv y h η gammaT gammaH σ hDeltaHCert
      hTupper hDeltaTDiag hDeltaTBound hTpertInv
    with ⟨DeltaH, hDeltaHBound, hdet⟩
  refine ⟨DeltaH, hDeltaHBound, ?_⟩
  have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
      simp [hsign]
  rw [hdet, abs_mul, abs_mul, hsign_abs, one_mul]

/--  support: diagonal similarity used to model the optional
    scaling of Hyman's Hessenberg matrix. -/
noncomputable def diagonalSimilarity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal d * A * Matrix.diagonal (fun i => (d i)⁻¹)

/--  support: transport a perturbation on the diagonally scaled
    matrix back to the original matrix. -/
noncomputable def diagonalUnscalePerturbation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (DeltaScaled : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (d i)⁻¹) * DeltaScaled * Matrix.diagonal d

theorem diagonalSimilarity_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    diagonalSimilarity d A i j =
      d i * A i j * (d j)⁻¹ := by
  simp [diagonalSimilarity, Matrix.mul_apply,
    Matrix.diagonal_apply, Finset.sum_ite_eq]

theorem diagonalUnscalePerturbation_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (DeltaScaled : Matrix ι ι ℝ) (i j : ι) :
    diagonalUnscalePerturbation d DeltaScaled i j =
      (d i)⁻¹ * DeltaScaled i j * d j := by
  simp [diagonalUnscalePerturbation, Matrix.mul_apply,
    Matrix.diagonal_apply, Finset.sum_ite_eq]

/-- Diagonal similarity preserves determinants.  This is the exact algebraic
    core behind the diagonal-scaling clause in. -/
theorem det_diagonalSimilarity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (A : Matrix ι ι ℝ)
    (hd : ∀ i : ι, d i ≠ 0) :
    Matrix.det (diagonalSimilarity d A) =
      Matrix.det A := by
  have hprod :
      (∏ i : ι, d i) * (∏ i : ι, (d i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (hd i))
  rw [diagonalSimilarity, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  calc
    (∏ i : ι, d i) * Matrix.det A * (∏ i : ι, (d i)⁻¹)
        = ((∏ i : ι, d i) * (∏ i : ι, (d i)⁻¹)) * Matrix.det A := by
            ring
    _ = Matrix.det A := by
            rw [hprod]
            ring

/-- A componentwise perturbation bound on the diagonally scaled matrix
    transports back to the same relative componentwise bound on the original
    matrix. -/
theorem unscaled_delta_bound_of_scaled
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (H DeltaScaled : Matrix ι ι ℝ) (gamma : ℝ)
    (hd : ∀ i : ι, d i ≠ 0)
    (hDeltaScaled : ∀ i j : ι,
      |DeltaScaled i j| ≤
        gamma * |diagonalSimilarity d H i j|) :
    ∀ i j : ι,
      |diagonalUnscalePerturbation d DeltaScaled i j| ≤
        gamma * |H i j| := by
  intro i j
  have hleft_nonneg : 0 ≤ |(d i)⁻¹| := abs_nonneg _
  have hright_nonneg : 0 ≤ |d j| := abs_nonneg _
  have hmul_left :=
    mul_le_mul_of_nonneg_left (hDeltaScaled i j) hleft_nonneg
  have hmul := mul_le_mul_of_nonneg_right hmul_left hright_nonneg
  have hdi : |(d i)⁻¹| * |d i| = 1 := by
    rw [abs_inv]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr (hd i))
  have hdj : |(d j)⁻¹| * |d j| = 1 := by
    rw [abs_inv]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr (hd j))
  calc
    |diagonalUnscalePerturbation d DeltaScaled i j|
        = |(d i)⁻¹| * |DeltaScaled i j| * |d j| := by
            rw [diagonalUnscalePerturbation_apply,
              abs_mul, abs_mul]
    _ ≤ |(d i)⁻¹| *
          (gamma * |diagonalSimilarity d H i j|) *
          |d j| := hmul
    _ = gamma * |H i j| := by
            rw [diagonalSimilarity_apply, abs_mul,
              abs_mul]
            calc
              |(d i)⁻¹| * (gamma * (|d i| * |H i j| * |(d j)⁻¹|)) *
                  |d j|
                  = gamma * |H i j| *
                      ((|(d i)⁻¹| * |d i|) * (|(d j)⁻¹| * |d j|)) := by
                      ring
              _ = gamma * |H i j| := by
                      rw [hdi, hdj]
                      ring

/--  diagonal-scaling transport: a determinant certificate and
    componentwise perturbation bound for the scaled Hessenberg matrix give the
    same determinant certificate and relative bound after unscaling. -/
theorem unscale_deltaH_det_of_diagonal_scaled_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Hscaled DeltaHscaled : Matrix ι ι ℝ) (d : ι → ℝ)
    (gamma theta : ℝ)
    (hd : ∀ i : ι, d i ≠ 0)
    (hHscaled : Hscaled = diagonalSimilarity d H)
    (hDeltaScaled : ∀ i j : ι, |DeltaHscaled i j| ≤ gamma * |Hscaled i j|)
    (hdetScaled : Matrix.det (Hscaled + DeltaHscaled) = theta) :
    ∃ DeltaH : Matrix ι ι ℝ,
      (∀ i j : ι, |DeltaH i j| ≤ gamma * |H i j|) ∧
      Matrix.det (H + DeltaH) = theta := by
  let DeltaH :=
    diagonalUnscalePerturbation d DeltaHscaled
  refine ⟨DeltaH, ?_, ?_⟩
  · apply unscaled_delta_bound_of_scaled d H DeltaHscaled gamma hd
    intro i j
    simpa [hHscaled] using hDeltaScaled i j
  · have hsim :
        diagonalSimilarity d (H + DeltaH) =
          Hscaled + DeltaHscaled := by
      ext i j
      simp [DeltaH, hHscaled, Matrix.add_apply,
        diagonalSimilarity_apply,
        diagonalUnscalePerturbation_apply]
      field_simp [hd i, hd j]
    have hdet :=
      det_diagonalSimilarity d (H + DeltaH) hd
    rw [← hdet, hsim, hdetScaled]

/--  diagonal-scaling wrapper for Hyman's method. Applying the
    existing perturbed Hyman determinant package to a diagonally scaled
    Hessenberg matrix and then unscaling gives the same relative
    componentwise `DeltaH` certificate for the original matrix. -/
theorem exists_deltaH_det_original_of_diagonal_scaled_upper_add_zero_diag
    {n : ℕ}
    (H Hscaled : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (d : Fin n ⊕ Unit → ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gammaT gammaH : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hd : ∀ i : Fin n ⊕ Unit, d i ≠ 0)
    (hHscaled : Hscaled = diagonalSimilarity d H)
    (hDeltaHScaledCert :
      ∃ DeltaHscaled : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
        (∀ i j, |DeltaHscaled i j| ≤ gammaH * |Hscaled i j|) ∧
        matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
          Matrix.submatrix (Hscaled + DeltaHscaled) σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaTDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaTBound : ∀ i j : Fin n, |DeltaT i j| ≤ gammaT * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
      Matrix.det (H + DeltaH) =
        (Equiv.Perm.sign σ : ℝ) *
          Matrix.det T * hymanSchur h y TpertInv η := by
  rcases
    exists_deltaH_det_original_of_upper_add_zero_diag
      Hscaled T DeltaT TpertInv y h η gammaT gammaH σ
      hDeltaHScaledCert hTupper hDeltaTDiag hDeltaTBound hTpertInv
    with ⟨DeltaHscaled, hDeltaHscaled, hdetScaled⟩
  exact
    unscale_deltaH_det_of_diagonal_scaled_det
      H Hscaled DeltaHscaled d gammaH
      ((Equiv.Perm.sign σ : ℝ) *
        Matrix.det T * hymanSchur h y TpertInv η)
      hd hHscaled hDeltaHscaled hdetScaled

/-- Absolute-value form of the diagonally scaled Hyman
    backward-error target. -/
theorem exists_deltaH_abs_det_original_of_diagonal_scaled_upper_add_zero_diag
    {n : ℕ}
    (H Hscaled : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (d : Fin n ⊕ Unit → ℝ)
    (T DeltaT TpertInv : Matrix (Fin n) (Fin n) ℝ)
    (y h : Fin n → ℝ) (η gammaT gammaH : ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit))
    (hd : ∀ i : Fin n ⊕ Unit, d i ≠ 0)
    (hHscaled : Hscaled = diagonalSimilarity d H)
    (hDeltaHScaledCert :
      ∃ DeltaHscaled : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
        (∀ i j, |DeltaHscaled i j| ≤ gammaH * |Hscaled i j|) ∧
        matrixInverseHymanBlockMatrix (T + DeltaT) y h η =
          Matrix.submatrix (Hscaled + DeltaHscaled) σ (Equiv.refl (Fin n ⊕ Unit)))
    (hTupper : T.BlockTriangular id)
    (hDeltaTDiag : ∀ i : Fin n, DeltaT i i = 0)
    (hDeltaTBound : ∀ i j : Fin n, |DeltaT i j| ≤ gammaT * |T i j|)
    (hTpertInv : IsLeftInverse n (T + DeltaT) TpertInv) :
    ∃ DeltaH : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      (∀ i j, |DeltaH i j| ≤ gammaH * |H i j|) ∧
      |Matrix.det (H + DeltaH)| =
        |Matrix.det T| * |hymanSchur h y TpertInv η| := by
  rcases
    exists_deltaH_det_original_of_diagonal_scaled_upper_add_zero_diag
      H Hscaled d T DeltaT TpertInv y h η gammaT gammaH σ
      hd hHscaled hDeltaHScaledCert hTupper hDeltaTDiag hDeltaTBound
      hTpertInv
    with ⟨DeltaH, hDeltaHBound, hdet⟩
  refine ⟨DeltaH, hDeltaHBound, ?_⟩
  have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
      simp [hsign]
  rw [hdet, abs_mul, abs_mul, hsign_abs, one_mul]

end NumStability

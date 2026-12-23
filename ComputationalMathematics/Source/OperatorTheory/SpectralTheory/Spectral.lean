/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.Schur
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SpectralSpec
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import ComputationalMathematics.Analysis.LinearOperators.Schur.Complex.NormalTriangular.Diagonal
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Spectral -/

set_option autoImplicit false
open scoped BigOperators Matrix
universe u

namespace NumStability.OperatorTheory

theorem spectralDecompositionWithMultiplicities : Specifications.spectralDecompositionWithMultiplicities.{u} := by
  classical
  intro H _ _ _ A hA E
  let n := Module.finrank ℂ H
  let M := LinearMap.toMatrix E.toBasis E.toBasis A
  have hM : IsStarNormal M := by
    let : IsStarNormal A := hA
    exact IsStarNormal.map (LinearMap.toMatrixOrthonormal E) A
  have hSchur : ∀ (Q : Matrix.unitaryGroup (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ),
      T.BlockTriangular id → M = (Q : Matrix _ _ ℂ) * T * (Q : Matrix _ _ ℂ)ᴴ → T.IsDiag := by
    intro Q T hUpper hMT
    let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) Q
    have hback : φ.symm M = T := by
      rw [show M = φ T from hMT]
      exact φ.symm_apply_apply T
    have hnormal : IsStarNormal T := by
      let : IsStarNormal M := hM
      exact hback ▸ IsStarNormal.map φ.symm M
    exact NumStability.normal_upperTriangular_isDiag
      (fun i j hji => hUpper (Fin.lt_def.mpr hji)) hnormal.star_comm_self.eq
  refine ⟨hM, hSchur, ?_⟩
  obtain ⟨b, -, hb⟩ := schurBasisAndCoordinates H A
  obtain ⟨Q, T, hQcols, hT, hUpper, hMT⟩ := hb E
  have hDiag : T.IsDiag := hSchur Q T hUpper hMT
  let eigenvalues := Matrix.diag T
  have hTD : T = Matrix.diagonal eigenvalues := hDiag.diagonal_diag.symm
  have hQHQ : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.prop
  have hQMT : (Q : Matrix _ _ ℂ)ᴴ * M * (Q : Matrix _ _ ℂ) = T := by
    rw [show M = (Q : Matrix _ _ ℂ) * T * (Q : Matrix _ _ ℂ)ᴴ from hMT]
    simp only [← Matrix.mul_assoc, hQHQ, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQHQ, Matrix.mul_one]
  have hMD : M = (Q : Matrix _ _ ℂ) * Matrix.diagonal eigenvalues *
      (Q : Matrix _ _ ℂ)ᴴ := by rw [← hTD]; exact hMT
  refine ⟨Q, eigenvalues, b, ?_, hQMT.trans hTD, hMD, ?_, ?_⟩
  · ext i j
    simpa only [LinearMap.toMatrix_apply, LinearMap.id_apply] using! hQcols i j
  · intro i
    apply b.toBasis.repr.injective
    ext j
    have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X j i) (hT.symm.trans hTD)
    by_cases hij : j = i
    · subst j
      simpa [LinearMap.toMatrix_apply, Matrix.diagonal_apply] using hentry
    · simpa [LinearMap.toMatrix_apply, Matrix.diagonal_apply, hij, Ne.symm hij] using hentry
  · rw [hMT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQHQ, Matrix.one_mul]
    exact Matrix.charpoly_of_isUpperTriangular T hUpper

end NumStability.OperatorTheory

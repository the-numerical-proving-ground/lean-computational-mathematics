/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.GramSchmidt.Triangularization
import ComputationalMathematics.Analysis.LinearOperators.Triangularization
import Mathlib.Analysis.Complex.Polynomial.Basic
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SchurSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SchurCoordinateTransport
import ComputationalMathematics.Analysis.LinearOperators.Schur.Complex.Triangulation

/-! # Schur -/

set_option autoImplicit false
open scoped Matrix
universe u

namespace NumStability.OperatorTheory

theorem schurBasisAndCoordinates : Specifications.schurBasisAndCoordinates.{u} := by
  classical
  intro H _ _ _ A
  obtain ⟨b, hb⟩ :=
    NumStability.exists_blockTriangular_toMatrix_of_finrank
      (K := ℂ) (Module.finrank ℂ H) (V := H) rfl A
  obtain ⟨Y, hY⟩ :=
    NumStability.exists_common_upperTriangular_orthonormalBasis_of_basis b
      (fun _ : Unit => A) (fun _ => hb)
  refine ⟨Y, ?_, ?_⟩
  · intro k x hx
    have hinv : Submodule.span ℂ (Y '' {i | i.val < k.val}) ≤
        (Submodule.span ℂ (Y '' {i | i.val < k.val})).comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      apply Y.toBasis.mem_span_image.mpr
      intro i hi
      by_contra hik
      have hj' : j.val < k.val := hj
      have hik' : ¬ i.val < k.val := hik
      have hji : j < i := Fin.lt_def.mpr (lt_of_lt_of_le hj' (Nat.le_of_not_gt hik'))
      have hz : Y.toBasis.repr (A (Y j)) i = 0 := by
        simpa only [LinearMap.toMatrix_apply] using! hY () hji
      exact (Finsupp.mem_support_iff.mp hi) hz
    exact hinv hx
  · intro E
    obtain ⟨Q, T, hcolumns, hmatrix, _, hconjugation⟩ :=
      NumStability.orthonormalBasis_unitary_matrix_transport E Y A
    exact ⟨Q, T, hcolumns, hmatrix, hmatrix ▸ hY (), hconjugation⟩

theorem schurMatrix : Specifications.schurMatrix := by
  intro n A
  obtain ⟨Q, T, hQ, hT, hUpper⟩ := NumStability.schur_triangulation A
  have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  refine ⟨⟨Q, hQ⟩, T, fun i j hji => hUpper i j hji, ?_⟩
  change A = Q * T * Qᴴ
  calc A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ]; simp
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = Q * T * Qᴴ := by rw [hT]

theorem schur : Specifications.schur.{u} :=
  ⟨schurBasisAndCoordinates, schurMatrix⟩

end NumStability.OperatorTheory

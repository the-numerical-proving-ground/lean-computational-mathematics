/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SchurFactoredSpec
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Schur specification -/

set_option autoImplicit false

open scoped Matrix

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Every initial span of this basis is preserved by the operator. -/
def schurInitialSpansInvariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (A : H →ₗ[ℂ] H) (Y : OrthonormalBasis (Fin n) ℂ H) : Prop :=
  Schur.invariantPrefixes A Y

/-- Existence of an invariant flag from an orthonormal basis and its unitary coordinate changes. -/
def schurBasisAndCoordinates : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let n := Module.finrank ℂ H
    ∃ Y : OrthonormalBasis (Fin n) ℂ H,
      schurInitialSpansInvariant A Y ∧
      ∀ E : OrthonormalBasis (Fin n) ℂ H,
        ∃ Q : Matrix.unitaryGroup (Fin n) ℂ,
          ∃ T : Matrix (Fin n) (Fin n) ℂ,
            (∀ i j : Fin n,
              (Q : Matrix (Fin n) (Fin n) ℂ) i j = E.repr (Y j) i) ∧
            T = LinearMap.toMatrix Y.toBasis Y.toBasis A ∧
            Matrix.BlockTriangular T (fun i : Fin n => i) ∧
            LinearMap.toMatrix E.toBasis E.toBasis A =
              (Q : Matrix (Fin n) (Fin n) ℂ) * T *
                (Q : Matrix (Fin n) (Fin n) ℂ).conjTranspose

/-- Unitary triangularization of a complex square matrix, including dimension zero. -/
def schurMatrix : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ Q : Matrix.unitaryGroup (Fin n) ℂ,
      ∃ T : Matrix (Fin n) (Fin n) ℂ,
        Matrix.BlockTriangular T (fun i : Fin n => i) ∧
        A = (Q : Matrix (Fin n) (Fin n) ℂ) * T *
          (Q : Matrix (Fin n) (Fin n) ℂ).conjTranspose

/-- Orthonormal triangularization and its matrix factorization. -/
def schur : Prop :=
  schurBasisAndCoordinates.{u} ∧ schurMatrix

end NumStability.OperatorTheory.Specifications

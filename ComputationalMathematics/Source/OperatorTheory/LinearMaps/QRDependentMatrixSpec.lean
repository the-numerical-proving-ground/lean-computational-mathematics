/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.QRDependentConstructionSpec
import Mathlib.LinearAlgebra.Matrix.Block

/-! # QRDependent Matrix specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Orthonormal completion of dependent input columns with a compatible triangular coefficient matrix. -/
def qrDependentWithMatrix : Prop :=
  qrDependentConstruction.{u} ∧
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ), ¬ IsUnit X →
      let column : Matrix (Fin n) (Fin n) ℂ → Fin n → EuclideanSpace ℂ (Fin n) :=
        fun B j => WithLp.toLp 2 (B.col j)
      let dependent : Fin n → Prop :=
        fun j => column X j ∈ Submodule.span ℂ (column X '' Set.Iio j)
      let residual : Matrix (Fin n) (Fin n) ℂ → Fin n → EuclideanSpace ℂ (Fin n) :=
        fun B j => column X j -
          ∑ i ∈ Finset.Iio j, inner ℂ (column B i) (column X j) • column B i
      ∃ Q₀ R : Matrix (Fin n) (Fin n) ℂ,
        (∃ j, column Q₀ j = 0) ∧
        (∀ j, (column Q₀ j = 0 ↔ dependent j) ∧
          (¬ dependent j →
            residual Q₀ j ≠ 0 ∧ column Q₀ j = (‖residual Q₀ j‖ : ℂ)⁻¹ • residual Q₀ j)) ∧
        Orthonormal ℂ (fun j : {j : Fin n // column Q₀ j ≠ 0} => column Q₀ j.val) ∧
        (∀ j, Submodule.span ℂ (column Q₀ '' Set.Iic j) =
          Submodule.span ℂ (column X '' Set.Iic j)) ∧
        Matrix.BlockTriangular R id ∧
        (∀ i, column Q₀ i = 0 → ∀ j, R i j = 0) ∧
        X = Q₀ * R ∧
        (∃ Q : Matrix (Fin n) (Fin n) ℂ,
          Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
          (∀ i, column Q₀ i ≠ 0 → column Q i = column Q₀ i) ∧ X = Q * R) ∧
        (∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ∈ Matrix.unitaryGroup (Fin n) ℂ →
          (∀ i, column Q₀ i ≠ 0 → column Q i = column Q₀ i) → X = Q * R)

end NumStability.OperatorTheory.Specifications

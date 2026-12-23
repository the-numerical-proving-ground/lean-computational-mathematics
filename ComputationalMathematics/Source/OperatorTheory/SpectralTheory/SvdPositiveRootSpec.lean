/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Star.Unitary

/-! # Svd Positive Root specification -/

set_option autoImplicit false
open scoped Matrix
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Ordered singular value decomposition using complete orthonormal bases. -/
noncomputable def fullOrthonormalSingularValueDecompositionPositiveRoot : Prop := by
  classical
  exact ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let n := Module.finrank ℂ H
    let G := (LinearMap.adjoint A).comp A
    let P := NumStability.positiveSquareRoot G
      (LinearMap.isPositive_adjoint_comp_self A)
    let hs : P.IsPositive := NumStability.positiveSquareRoot_isPositive G
      (LinearMap.isPositive_adjoint_comp_self A)
    let s : Fin n → ℝ := hs.isSymmetric.eigenvalues rfl
    let e := stdOrthonormalBasis ℂ H
    let M := LinearMap.toMatrix e.toBasis e.toBasis A
    ∃ q w : OrthonormalBasis (Fin n) ℂ H,
      let W := LinearMap.toMatrix w.toBasis e.toBasis (LinearMap.id : H →ₗ[ℂ] H)
      let Q := LinearMap.toMatrix q.toBasis e.toBasis (LinearMap.id : H →ₗ[ℂ] H)
      W ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
      Q ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
      Wᴴ * M * Q = Matrix.diagonal (fun i => (s i : ℂ))

end NumStability.OperatorTheory.Specifications

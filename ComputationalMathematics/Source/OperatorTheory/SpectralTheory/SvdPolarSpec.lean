/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.AbsoluteValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.SelfAdjoint

/-! # Svd Polar specification -/

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Paired singular vector equations obtained from an ordered decomposition. -/
def singularVectorsFromOrderedDecomposition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let n := Module.finrank ℂ H
    let e := stdOrthonormalBasis ℂ H
    let M := LinearMap.toMatrix e.toBasis e.toBasis A
    let s : Fin n → ℝ := NumStability.linearMapSingularValue A
    ∀ w q : OrthonormalBasis (Fin n) ℂ H,
      let W := LinearMap.toMatrix w.toBasis e.toBasis (LinearMap.id : H →ₗ[ℂ] H)
      let Q := LinearMap.toMatrix q.toBasis e.toBasis (LinearMap.id : H →ₗ[ℂ] H)
      Wᴴ * M * Q = Matrix.diagonal (fun i => (s i : ℂ)) →
      ∀ i : Fin n,
        (q i ≠ 0 ∧ ‖q i‖ = 1 ∧
          (LinearMap.adjoint A) (A (q i)) = ((s i ^ 2 : ℝ) : ℂ) • q i) ∧
        (w i ≠ 0 ∧ ‖w i‖ = 1 ∧
          A ((LinearMap.adjoint A) (w i)) = ((s i ^ 2 : ℝ) : ℂ) • w i)

end NumStability.OperatorTheory.Specifications

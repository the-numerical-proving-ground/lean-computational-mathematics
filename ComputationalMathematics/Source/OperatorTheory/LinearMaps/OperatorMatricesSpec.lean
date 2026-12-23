/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Operator Matrices specification -/

set_option autoImplicit false

universe u v w

namespace NumStability.OperatorTheory.Specifications

/-- Matrix entries of a linear map relative to specified domain and codomain bases. -/
def operatorMatrices : Prop :=
  (∀ (V : Type u) (W : Type v)
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (n m : ℕ) (E : Module.Basis (Fin n) ℂ V)
      (F : Module.Basis (Fin m) ℂ W) (A : V →ₗ[ℂ] W),
    ∃! M : Matrix (Fin m) (Fin n) ℂ,
      ∀ x : V, (fun i => F.repr (A x) i) = M.mulVec (fun j => E.repr x j)) ∧
  (∀ (H : Type u) (K : Type v)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      (n m : ℕ) (E : OrthonormalBasis (Fin n) ℂ H)
      (F : OrthonormalBasis (Fin m) ℂ K) (A : H →ₗ[ℂ] K)
      (i : Fin m) (j : Fin n),
    LinearMap.toMatrix E.toBasis F.toBasis A i j = inner ℂ (F i) (A (E j)))

/-- Pairing identity and conjugate-transpose matrix of the adjoint. -/
def operatorAdjoint : Prop :=
  ∀ (H : Type u) (K : Type v)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      (A : H →ₗ[ℂ] K),
    (∀ (x : H) (z : K), inner ℂ z (A x) = inner ℂ (LinearMap.adjoint A z) x) ∧
    (∀ B : K →ₗ[ℂ] H,
      (∀ (x : H) (z : K), inner ℂ z (A x) = inner ℂ (B z) x) →
        B = LinearMap.adjoint A)

end NumStability.OperatorTheory.Specifications

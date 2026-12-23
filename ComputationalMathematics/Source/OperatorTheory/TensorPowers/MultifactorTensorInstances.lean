/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist
import ComputationalMathematics.Analysis.TensorProduct.DependentPresentation
import ComputationalMathematics.Analysis.TensorProduct.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Multifactor Tensor Instances -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory.Specifications.SharedMultifactor

/-- Evaluation of the functional corresponding to a vector under the given equivalence. -/
def evaluateFunctionalEquivalence
    {ι : Type*} {Q : Type*} [AddCommMonoid Q] [Module ℂ Q]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : Q ≃ₛₗ[σ] MultilinearMap (RingHom.id ℂ) V ℂ) (q : Q) (x : ∀ i, V i) : ℂ :=
  E q x

/-- Vector selected from an orthonormal basis. -/
def orthonormalBasisValue {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : OrthonormalBasis ι ℂ X) (i : ι) : X :=
  b i

/-- Coordinate of a vector with respect to an orthonormal basis. -/
def orthonormalBasisCoordinate {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : OrthonormalBasis ι ℂ X) (q : X) (i : ι) : ℂ :=
  b.repr q i

/-- Value of a bundled sesquilinear form on two vectors. -/
def evaluateSesquilinearForm {Q : Type*} [AddCommMonoid Q] [Module ℂ Q]
    (B : Q →ₛₗ[starRingEnd ℂ] Q →ₗ[ℂ] ℂ) (x y : Q) : ℂ :=
  B x y

/-- Evaluation of a linear endomorphism at a vector. -/
def evaluateEndomorphism {Q : Type*} [AddCommMonoid Q] [Module ℂ Q]
    (A : Q →ₗ[ℂ] Q) (x : Q) : Q :=
  A x

open MultilinearForms
open PiTensorPresentation (Space Free project symbol relationSpan)

section Quotient

variable {k : ℕ} {H : Fin k → Type u} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

local notation "Q" => Space ℂ H
local notation "Twisted" => (fun i => ScalarTwist true (H i))

end Quotient

end NumStability.OperatorTheory.Specifications.SharedMultifactor

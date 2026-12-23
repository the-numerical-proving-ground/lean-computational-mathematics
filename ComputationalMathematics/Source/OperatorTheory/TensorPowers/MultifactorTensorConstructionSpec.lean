/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist
import ComputationalMathematics.Analysis.TensorProduct.DependentPresentation
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorNamedOperands
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerDimensionSpec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Multifactor Tensor Construction specification -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory.Specifications

open MultilinearForms
open PiTensorPresentation (Space Free project symbol relationSpan)

variable {k : ℕ} {H : Fin k → Type u} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

/-- Evaluation of functionals represented by product tensors. -/
def multifactorFunctionalEvaluation
    (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
    (Ψ : Space ℂ H ≃ₛₗ[starRingEnd ℂ] MultilinearMap (RingHom.id ℂ) H ℂ) : Prop :=
  NamedMultifactor.hasFunctionalRealizations H Φ Ψ

/-- Inner product determined by multiplying the pairings on the factors. -/
def multifactorProductPairing (core : InnerProductSpace.Core ℂ (Space ℂ H)) : Prop :=
  (∀ x y : ∀ i, H i, core.inner (project ℂ H (symbol ℂ H x))
    (project ℂ H (symbol ℂ H y)) = ∏ i, inner ℂ (x i) (y i)) ∧
  (∀ E D : Free ℂ H, core.inner (project ℂ H E) (project ℂ H D) =
    E.sum (fun x a => D.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i)))) ∧
  (∀ q : Space ℂ H, (core.inner q q).im = 0 ∧ 0 ≤ (core.inner q q).re ∧
    (core.inner q q = 0 ↔ q = 0)) ∧
  (∀ E E' D D' : Free ℂ H, E - E' ∈ relationSpan ℂ H → D - D' ∈ relationSpan ℂ H →
    E.sum (fun x a => D.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i))) =
    E'.sum (fun x a => D'.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i)))) ∧
  (∀ B : Space ℂ H →ₛₗ[starRingEnd ℂ] Space ℂ H →ₗ[ℂ] ℂ,
    (∀ x y : ∀ i, H i, B (project ℂ H (symbol ℂ H x)) (project ℂ H (symbol ℂ H y)) =
      ∏ i, inner ℂ (x i) (y i)) →
    ∀ q r : Space ℂ H, B q r = core.inner q r)

variable [∀ i, FiniteDimensional ℂ (H i)]

/-- Construction of an orthonormal basis by taking products of basis vectors. -/
def multifactorProductBasis
    (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
    (core : InnerProductSpace.Core ℂ (Space ℂ H)) : Prop :=
  let I := fun i : Fin k => Fin (Module.finrank ℂ (H i))
  letI : Fintype (∀ i, I i) := @Pi.instFintype (Fin k) I (Classical.decEq (Fin k)) _ _
  letI : NormedAddCommGroup (Space ℂ H) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Space ℂ H) := InnerProductSpace.ofCore core.toCore
  ∀ (e : ∀ i, OrthonormalBasis (I i) ℂ (H i)),
    ∃ b : OrthonormalBasis (∀ i, I i) ℂ (Space ℂ H),
      (∀ p : ∀ i, I i, b p = project ℂ H (symbol ℂ H (fun i => e i (p i)))) ∧
      (∀ (q : Space ℂ H) (p : ∀ i, I i), b.repr q p = Φ q (fun i => e i (p i))) ∧
      (∀ F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ,
        ∃! c : (∀ i, I i) → ℂ, ∀ x : ∀ i, H i,
          F x = ∑ p : (∀ i, I i), c p * ∏ i, inner ℂ (x i) (e i (p i)))

/-- Simultaneous realization of the product pairing, basis and functional evaluations. -/
def severalFactorTensorConstruction : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)],
    ∃ (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
      (Ψ : Space ℂ H ≃ₛₗ[starRingEnd ℂ] MultilinearMap (RingHom.id ℂ) H ℂ),
    multifactorFunctionalEvaluation Φ Ψ ∧
      ∃ core : InnerProductSpace.Core ℂ (Space ℂ H),
        multifactorProductPairing core ∧ multifactorProductBasis Φ core

/-- Tensor product of a finite family, its product basis and its elementary generators. -/
def multifactorTensorConstruction : Prop :=
  severalFactorTensorConstruction.{u} ∧ tensorPowerDimension.{u}

end NumStability.OperatorTheory.Specifications

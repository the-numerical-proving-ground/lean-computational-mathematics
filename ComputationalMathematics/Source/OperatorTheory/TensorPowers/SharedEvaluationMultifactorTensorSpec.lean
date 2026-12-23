/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerSpecification
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorTensorInstances
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist
import ComputationalMathematics.Analysis.TensorProduct.DependentPresentation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Shared Evaluation Multifactor Tensor specification -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

universe u

namespace NumStability.OperatorTheory.Specifications.SharedMultifactor

open MultilinearForms
open PiTensorPresentation (Space Free project symbol relationSpan)

variable {k : ℕ} {H : Fin k → Type u} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)]

/-- Pointwise evaluation formulas for the functional realizations of a family of tensors. -/
def multifactorFunctionalEvaluationPointwise
    (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
    (Ψ : Space ℂ H ≃ₛₗ[starRingEnd ℂ] MultilinearMap (RingHom.id ℂ) H ℂ) : Prop :=
  let F := Free ℂ H
  let Q := Space ℂ H
  let Tuple := (i : Fin k) → H i
  let projectClass : F → Q := project ℂ H
  let evalPhi (q : Q) (u : Tuple) := evaluateFunctionalEquivalence Φ q u
  let evalPsi (q : Q) (u : Tuple) := evaluateFunctionalEquivalence Ψ q u
  let factorProduct (x y : Tuple) := ∏ i, inner ℂ (x i) (y i)
  let conjugate : ℂ → ℂ := star
  (∀ (E : F) (u : Tuple),
    evalPhi (projectClass E) u = E.sum (fun x a => a * factorProduct u x)) ∧
  (∀ (E : F) (u : Tuple),
    evalPsi (projectClass E) u = E.sum (fun x a => conjugate a * factorProduct x u)) ∧
  (∀ (q : Q) (u : Tuple), evalPsi q u = conjugate (evalPhi q u))

/-- Evaluation of the product pairing on generators. -/
def multifactorProductPairingPointwise (core : InnerProductSpace.Core ℂ (Space ℂ H)) : Prop :=
  let F := Free ℂ H
  let Q := Space ℂ H
  let Tuple := (i : Fin k) → H i
  let projectClass : F → Q := project ℂ H
  let elementaryClass (x : Tuple) := projectClass (symbol ℂ H x)
  let sameClass (E E' : F) := E - E' ∈ relationSpan ℂ H
  let innerValue : Q → Q → ℂ := core.inner
  let factorProduct (x y : Tuple) := ∏ i, inner ℂ (x i) (y i)
  let pairSum (E D : F) :=
    E.sum (fun x a => D.sum (fun y b => star a * b * factorProduct x y))
  let Form := Q →ₛₗ[starRingEnd ℂ] Q →ₗ[ℂ] ℂ
  let evalForm (B : Form) (q r : Q) := evaluateSesquilinearForm B q r
  (∀ x y : Tuple, innerValue (elementaryClass x) (elementaryClass y) = factorProduct x y) ∧
  (∀ E D : F, innerValue (projectClass E) (projectClass D) = pairSum E D) ∧
  (∀ q : Q, let d := innerValue q q
    d.im = 0 ∧ 0 ≤ d.re ∧ (d = 0 ↔ q = 0)) ∧
  (∀ E E' D D' : F, sameClass E E' → sameClass D D' → pairSum E D = pairSum E' D') ∧
  (∀ B : Form,
    (∀ x y : Tuple, evalForm B (elementaryClass x) (elementaryClass y) = factorProduct x y) →
    ∀ q r : Q, evalForm B q r = innerValue q r)

variable [∀ i, FiniteDimensional ℂ (H i)]

/-- Coordinates of elementary tensors in a product basis. -/
def multifactorProductBasisPointwise
    (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
    (core : InnerProductSpace.Core ℂ (Space ℂ H)) : Prop :=
  let Q := Space ℂ H
  let Tuple := (i : Fin k) → H i
  let I := fun i : Fin k => Fin (Module.finrank ℂ (H i))
  let Index := (i : Fin k) → I i
  letI : Fintype Index := @Pi.instFintype (Fin k) I (Classical.decEq (Fin k)) _ _
  letI : NormedAddCommGroup Q := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ Q := InnerProductSpace.ofCore core.toCore
  let evalPhi (q : Q) (u : Tuple) := evaluateFunctionalEquivalence Φ q u
  let elementaryClass (x : Tuple) := project ℂ H (symbol ℂ H x)
  ∀ (e : ∀ i, OrthonormalBasis (I i) ℂ (H i)),
    let factors (p : Index) : Tuple := fun i => orthonormalBasisValue (e i) (p i)
    ∃ b : OrthonormalBasis Index ℂ Q,
      (∀ p : Index, orthonormalBasisValue b p = elementaryClass (factors p)) ∧
      (∀ (q : Q) (p : Index), orthonormalBasisCoordinate b q p = evalPhi q (factors p)) ∧
      (∀ F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ,
        ∃! c : Index → ℂ, ∀ x : Tuple,
          F x = ∑ p : Index, c p * ∏ i, inner ℂ (x i) (factors p i))

/-- Functional, pairing and coordinate identities on elementary tensors of a finite family. -/
def severalFactorTensorConstructionPointwise : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)],
    ∃ (Φ : Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
      (Ψ : Space ℂ H ≃ₛₗ[starRingEnd ℂ] MultilinearMap (RingHom.id ℂ) H ℂ),
    multifactorFunctionalEvaluationPointwise Φ Ψ ∧
      ∃ core : InnerProductSpace.Core ℂ (Space ℂ H),
        multifactorProductPairingPointwise core ∧ multifactorProductBasisPointwise Φ core

/-- Dimension of the space spanned by repeated tensor generators. -/
def tensorPowerDimensionPointwise : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (k : ℕ), 0 < k →
    let T := PiTensorProduct ℂ (fun _ : Fin k => H)
    let Tuple := Fin k → H
    let elementary (x : Tuple) : T := PiTensorProduct.tprod ℂ x
    let evalOperator (Q : T →ₗ[ℂ] T) (t : T) := evaluateEndomorphism Q t
    delta% tensorPowerSpecification H k T (fun A =>
        let P : T →ₗ[ℂ] T := PiTensorProduct.map (fun _ : Fin k => A)
        let applyFactors (x : Tuple) : Tuple := fun i => evaluateEndomorphism A (x i)
        let agrees (Q : T →ₗ[ℂ] T) := ∀ x : Tuple,
          evalOperator Q (elementary x) = elementary (applyFactors x)
        delta% uniquePowerAction P agrees)

/-- Product basis and operator formulas tested on tuples of factor vectors. -/
def multifactorTensorConstructionPointwise : Prop :=
  severalFactorTensorConstructionPointwise.{u} ∧ tensorPowerDimensionPointwise.{u}

end NumStability.OperatorTheory.Specifications.SharedMultifactor

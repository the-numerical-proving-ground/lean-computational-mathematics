/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorTensorOperands
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.SharedEvaluationMultifactorTensorSpec
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerSpecification

/-! # Multifactor Named Operands -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

universe u

namespace NumStability.OperatorTheory.Specifications.NamedMultifactor
open MultilinearForms
open PiTensorPresentation (Space Free symbol relationSpan)
open SharedMultifactor (evaluateFunctionalEquivalence orthonormalBasisValue evaluateSesquilinearForm
  evaluateEndomorphism)

variable {k : ℕ} (H : Fin k → Type u)

variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Realization of tensor classes as functionals under the two scalar conventions. -/
def hasFunctionalRealizations (Φ : ConjugateRealization H) (Ψ : OrdinaryRealization H) : Prop :=
  (∀ E x, conjugateEvaluation H Φ (classOf H E) x = representativeConjugateValue H E x) ∧
  (∀ E x, ordinaryEvaluation H Ψ (classOf H E) x = representativeOrdinaryValue H E x) ∧
  (∀ q x, ordinaryEvaluation H Ψ q x = star (conjugateEvaluation H Φ q x))

/-- Strict positivity of the diagonal pairing at every nonzero vector. -/
def isDefiniteDiagonal (core : PairingCore H) (q : Tensor H) : Prop :=
  let z := corePairing H core q q
  z.im = 0 ∧ 0 ≤ z.re ∧ (z = 0 ↔ q = 0)

/-- Sesquilinear product pairing with the specified values on elementary tensors. -/
def hasProductPairing (core : PairingCore H) : Prop :=
  (∀ x y, corePairing H core (elementaryClass H x) (elementaryClass H y) = factorPairing H x y) ∧
  (∀ E D, corePairing H core (classOf H E) (classOf H D) = representativePairing H E D) ∧
  (∀ q, isDefiniteDiagonal H core q) ∧
  (∀ E E' D D', sameRepresentedTensor H E E' → sameRepresentedTensor H D D' →
    representativePairing H E D = representativePairing H E' D') ∧
  (∀ B : Form H,
    (∀ x y, formValue H B (elementaryClass H x) (elementaryClass H y) = factorPairing H x y) →
    ∀ q r, formValue H B q r = corePairing H core q r)

variable [∀ i, FiniteDimensional ℂ (H i)]

/-- Index type for the orthonormal basis in a single slot. -/
abbrev SlotIndex (i : Fin k) := Fin (Module.finrank ℂ (H i))
/-- Multi-indices selecting one basis vector from each factor. -/
abbrev ProductIndex := (i : Fin k) → SlotIndex H i
/-- Choice of an orthonormal basis in every factor. -/
abbrev FactorBases := (i : Fin k) → OrthonormalBasis (SlotIndex H i) ℂ (H i)

/-- Finite enumeration of the product of the slot index types. -/
@[instance_reducible] def productIndexFintype : Fintype (ProductIndex H) :=
  @Pi.instFintype (Fin k) (SlotIndex H) (Classical.decEq (Fin k)) _ _

/-- Normed additive group induced by the inner product core on the quotient. -/
@[instance_reducible] def coreNormedGroup (core : PairingCore H) : NormedAddCommGroup (Tensor H) :=
  core.toNormedAddCommGroup

/-- Inner product structure associated with the specified core. -/
@[instance_reducible] def coreInnerProduct (core : PairingCore H) :
    @InnerProductSpace ℂ (Tensor H) _ (coreNormedGroup H core).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore core.toCore

/-- Orthonormal basis of the tensor quotient indexed by product indices. -/
abbrev ProductBasis (core : PairingCore H) : Type _ :=
  letI := productIndexFintype H
  letI := coreNormedGroup H core
  letI := coreInnerProduct H core
  OrthonormalBasis (ProductIndex H) ℂ (Tensor H)

/-- Tuple of basis vectors associated with a multi-index. -/
def factorTuple (e : FactorBases H) (p : ProductIndex H) : Tuple H :=
  fun i => orthonormalBasisValue (e i) (p i)

/-- Vector of the product basis at the indicated index. -/
def basisValue (core : PairingCore H) (b : ProductBasis H core) (p : ProductIndex H) : Tensor H :=
  letI := productIndexFintype H
  letI := coreNormedGroup H core
  letI := coreInnerProduct H core
  orthonormalBasisValue b p

/-- Coordinate of a vector in the product basis. -/
def basisCoefficient (core : PairingCore H) (b : ProductBasis H core)
    (q : Tensor H) (p : ProductIndex H) : ℂ :=
  corePairing H core (basisValue H core b p) q

/-- Sum reconstructing a tensor from its product basis coordinates. -/
def productBasisExpansion (e : FactorBases H) (c : ProductIndex H → ℂ) (x : Tuple H) : ℂ :=
  letI := productIndexFintype H
  ∑ p : ProductIndex H, c p * factorPairing H x (factorTuple H e p)

/-- Existence of a product basis with the prescribed vectors and expansion. -/
def hasProductBasis (Φ : ConjugateRealization H) (core : PairingCore H) : Prop :=
  ∀ e : FactorBases H,
    ∃ b : ProductBasis H core,
      (∀ p, basisValue H core b p = elementaryClass H (factorTuple H e p)) ∧
      (∀ q p, basisCoefficient H core b q p = conjugateEvaluation H Φ q (factorTuple H e p)) ∧
      (∀ F : ConjugateFunctional H, ∃! c : ProductIndex H → ℂ,
        ∀ x : Tuple H, F x = productBasisExpansion H e c x)

/-- Tensor quotient, product basis and operator identities for a finite family of factors. -/
def severalFactorTensorConstruction : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)],
    ∃ (Φ : ConjugateRealization H) (Ψ : OrdinaryRealization H),
      hasFunctionalRealizations H Φ Ψ ∧
      ∃ core : PairingCore H, hasProductPairing H core ∧ hasProductBasis H Φ core

section RepeatedPower

variable (V : Type u) [AddCommGroup V] [Module ℂ V] (n : ℕ)

/-- Tensor power with a fixed number of identical factors. -/
abbrev Power := PiTensorProduct ℂ (fun _ : Fin n => V)

/-- Elementary tensor generating the repeated-factor space. -/
def powerGenerator (x : Fin n → V) : Power V n := PiTensorProduct.tprod ℂ x

/-- Endomorphism of a tensor power acting by the same operator on all factors. -/
def repeatedOperator (A : V →ₗ[ℂ] V) : Power V n →ₗ[ℂ] Power V n :=
  PiTensorProduct.map (fun _ : Fin n => A)

/-- Tuple obtained by applying the factor map in each slot. -/
def factorAction (A : V →ₗ[ℂ] V) (x : Fin n → V) : Fin n → V :=
  fun i => evaluateEndomorphism A (x i)

/-- Agreement with the prescribed action on tensor generators. -/
def hasPowerAction (A : V →ₗ[ℂ] V) (P : Power V n →ₗ[ℂ] Power V n) : Prop :=
  ∀ x, evaluateEndomorphism P (powerGenerator V n x) = powerGenerator V n (factorAction V n A x)

/-- Existence and uniqueness of a linear map with the repeated action on generators. -/
def hasUniqueRepeatedAction (A : V →ₗ[ℂ] V) : Prop :=
  hasPowerAction V n A (repeatedOperator V n A) ∧
    ∀ P, hasPowerAction V n A P → P = repeatedOperator V n A

end RepeatedPower

/-- Dimension of a tensor power in terms of the dimension of one factor. -/
def tensorPowerDimension : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (n : ℕ), 0 < n →
    delta% tensorPowerSpecification V n (Power V n) (hasUniqueRepeatedAction V n)

/-- Tensor product of a finite family, its product basis and its elementary generators. -/
def multifactorTensorConstruction : Prop :=
  severalFactorTensorConstruction.{u} ∧ tensorPowerDimension.{u}

end NumStability.OperatorTheory.Specifications.NamedMultifactor

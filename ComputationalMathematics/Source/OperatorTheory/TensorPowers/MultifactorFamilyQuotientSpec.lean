/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorCompactQuotientActions
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorNamedOperands

/-! # Multifactor Family Quotient specification -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory.Specifications.MultifactorFamilyQuotient

open NamedMultifactor
open SharedMultifactor (evaluateEndomorphism)

variable {k : ℕ} (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]

/-- One indexed family of vectors in each factor. -/
abbrev FactorFamilies := (i : Fin k) → SlotIndex H i → H i

/-- Tuple obtained by evaluating each factor family at the corresponding component of a product index. -/
def familyTuple (e : FactorFamilies H) (p : ProductIndex H) : Tuple H :=
  fun i => e i (p i)

/-- Elementary tensors indexed by the Cartesian product of the factor indices. -/
def productFamily (e : FactorFamilies H) (p : ProductIndex H) : Tensor H :=
  elementaryClass H (familyTuple H e p)

/-- Linear combination of product vectors with the given coefficient family. -/
def familyExpansion (e : FactorFamilies H) (c : ProductIndex H → ℂ) (x : Tuple H) : ℂ :=
  letI := productIndexFintype H
  ∑ p : ProductIndex H, c p * factorPairing H x (familyTuple H e p)

/-- Orthonormality and completeness of the family of elementary tensors. -/
def hasCompleteProductFamily (Φ : ConjugateRealization H) (core : PairingCore H) : Prop :=
  ∀ e : FactorFamilies H,
    (∀ i, Orthonormal ℂ (e i)) →
    (∀ i, Submodule.span ℂ (Set.range (e i)) = ⊤) →
    (∀ p q, corePairing H core (productFamily H e p) (productFamily H e q) =
      @ite ℂ (p = q) (Classical.propDecidable _) 1 0) ∧
    Submodule.span ℂ (Set.range (productFamily H e)) = ⊤ ∧
    (∀ q p, corePairing H core (productFamily H e p) q =
      conjugateEvaluation H Φ q (familyTuple H e p)) ∧
    (∀ F : ConjugateFunctional H, ∃! c : ProductIndex H → ℂ,
      ∀ x : Tuple H, F x = familyExpansion H e c x)

/-- Compatibility of complex scaling on representatives, slots and quotient classes. -/
def quotientScalarLaws : Prop :=
  (∀ (c : ℂ) (E : Representatives H),
    classOf H (c • E) = SMul.smul (self := directQuotientScalar H) c (classOf H E)) ∧
  (∀ (m : Tuple H) (i : Fin k) (c : ℂ) (x : H i),
    elementaryClass H (Function.update m i (SMul.smul (self := factorModuleScalar H i) c x)) =
      SMul.smul (self := quotientModuleScalar H) c (elementaryClass H (Function.update m i x)))

/-- Multilinear quotient construction with its functional representations and product pairing. -/
def severalFactorConstruction : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)],
    ∃ (Φ : ConjugateRealization H) (Ψ : OrdinaryRealization H),
      hasFunctionalRealizations H Φ Ψ ∧ quotientScalarLaws H ∧
      ∃ core : PairingCore H, hasProductPairing H core ∧ hasCompleteProductFamily H Φ core

/-- Linear endomorphisms of a complex module. -/
abbrev ComplexEndomorphism (Q : Type u) [AddCommMonoid Q] [Module ℂ Q] := Q →ₗ[ℂ] Q

section Repeated

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ)

/-- Multilinear quotient for a family of identical factors. -/
abbrev RepeatedTensor := Tensor (fun _ : Fin n => V)
/-- Linear endomorphisms of the repeated-factor quotient. -/
abbrev RepeatedEndomorphism := ComplexEndomorphism (RepeatedTensor V n)

/-- Quotient class of an elementary tensor in the repeated-factor presentation. -/
def repeatedClass (x : Fin n → V) : RepeatedTensor V n :=
  elementaryClass (fun _ : Fin n => V) x

/-- Prescribed action of a repeated operator on elementary tensors. -/
def repeatedActionRule (A : ComplexEndomorphism V) (P : RepeatedEndomorphism V n) : Prop :=
  ∀ x, evaluateEndomorphism P (repeatedClass V n x) =
    repeatedClass V n (fun i => evaluateEndomorphism A (x i))

end Repeated

/-- Dimension formula for the repeated-factor quotient. -/
def repeatedTensorDimension : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (n : ℕ), 0 < n →
    FiniteDimensional ℂ (RepeatedTensor V n) ∧
    Module.finrank ℂ (RepeatedTensor V n) = (Module.finrank ℂ V) ^ n ∧
    ∀ A : ComplexEndomorphism V, ∃! P, repeatedActionRule V n A P

/-- Tensor product of a finite family, its product basis and its elementary generators. -/
def multifactorTensorConstruction : Prop :=
  severalFactorConstruction.{u} ∧ repeatedTensorDimension.{u}

end NumStability.OperatorTheory.Specifications.MultifactorFamilyQuotient

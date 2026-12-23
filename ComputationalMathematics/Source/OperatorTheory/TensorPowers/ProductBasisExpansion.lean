/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorFamilyQuotientSpec
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorScalarLaws

/-! # Product Basis Expansion -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory

open Specifications.NamedMultifactor Specifications.MultifactorFamilyQuotient

section Basis

variable {k : ℕ} (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

private theorem familyExpansion_eq (e : FactorFamilies H) (E : FactorBases H)
    (hE : ∀ p, factorTuple H E p = familyTuple H e p)
    (c : ProductIndex H → ℂ) (x : Tuple H) :
    productBasisExpansion H E c x = familyExpansion H e c x := by
  unfold productBasisExpansion familyExpansion
  simp only [hE]

theorem completeProductFamily_iff (Φ : ConjugateRealization H) (core : PairingCore H) :
    hasCompleteProductFamily H Φ core ↔ hasProductBasis H Φ core := by
  classical
  let : Fintype (ProductIndex H) := productIndexFintype H
  let : DecidableEq (ProductIndex H) := fun a b => Classical.propDecidable (a = b)
  let : NormedAddCommGroup (Tensor H) := coreNormedGroup H core
  let : InnerProductSpace ℂ (Tensor H) := coreInnerProduct H core
  constructor
  · intro h E
    let e : FactorFamilies H := fun i => E i
    have hE (p : ProductIndex H) : factorTuple H E p = familyTuple H e p := rfl
    have heo (i : Fin k) : Orthonormal ℂ (e i) := (E i).orthonormal
    have hes (i : Fin k) : Submodule.span ℂ (Set.range (e i)) = ⊤ := (E i).toBasis.span_eq
    obtain ⟨ho, hs, hc, hx⟩ := h e heo hes
    have hb : Orthonormal ℂ (productFamily H e) := orthonormal_iff_ite.mpr ho
    let b : ProductBasis H core := OrthonormalBasis.mk hb (le_of_eq hs.symm)
    have hbval (p : ProductIndex H) : basisValue H core b p = productFamily H e p :=
      congrFun (OrthonormalBasis.coe_mk hb (le_of_eq hs.symm)) p
    refine ⟨b, ?_, ?_, ?_⟩
    · intro p
      exact (hbval p).trans (congrArg (elementaryClass H) (hE p).symm)
    · intro q p
      simpa only [basisCoefficient, hbval, hE] using hc q p
    · intro F
      simpa only [familyExpansion_eq H e E hE] using hx F
  · intro h e heo hes
    let E : FactorBases H := fun i => OrthonormalBasis.mk (heo i) (le_of_eq (hes i).symm)
    have hE (p : ProductIndex H) : factorTuple H E p = familyTuple H e p := by
      funext i
      exact congrFun (OrthonormalBasis.coe_mk (heo i) (le_of_eq (hes i).symm)) (p i)
    obtain ⟨b, hb, hc, hx⟩ := h E
    have hbval (p : ProductIndex H) : basisValue H core b p = productFamily H e p :=
      (hb p).trans (congrArg (elementaryClass H) (hE p))
    have hbfun : (⇑b : ProductIndex H → Tensor H) = productFamily H e := funext hbval
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hb' : Orthonormal ℂ (productFamily H e) := hbfun ▸ b.orthonormal
      exact orthonormal_iff_ite.mp hb'
    · rw [← hbfun]
      exact b.toBasis.span_eq
    · intro q p
      simpa only [basisCoefficient, hbval, hE] using hc q p
    · intro F
      simpa only [familyExpansion_eq H e E hE] using hx F

end Basis

section Repeated

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ)

/-- Canonical identification of the repeated-factor quotient with a tensor power. -/
def repeatedPresentationEquiv : RepeatedTensor V n ≃ₗ[ℂ] Power V n :=
  PiTensorPresentation.canonicalEquiv ℂ (fun _ : Fin n => V)

@[simp] theorem repeatedPresentationEquiv_class (x : Fin n → V) :
    repeatedPresentationEquiv V n (repeatedClass V n x) = powerGenerator V n x :=
  PiTensorPresentation.canonicalEquiv_symbol ℂ (fun _ : Fin n => V) x

theorem repeatedActionRule_iff_conjugated (A : V →ₗ[ℂ] V)
    (P : RepeatedTensor V n →ₗ[ℂ] RepeatedTensor V n) :
    repeatedActionRule V n A P ↔ hasPowerAction V n A ((repeatedPresentationEquiv V n).conj P) := by
  let E := repeatedPresentationEquiv V n
  have hE (x : Fin n → V) : E (repeatedClass V n x) = powerGenerator V n x :=
    repeatedPresentationEquiv_class V n x
  have hEs (x : Fin n → V) : E.symm (powerGenerator V n x) = repeatedClass V n x :=
    E.symm_apply_eq.mpr (hE x).symm
  constructor <;> intro h x
  · change E.conj P (powerGenerator V n x) = powerGenerator V n (fun i => A (x i))
    have hP : P (repeatedClass V n x) = repeatedClass V n (fun i => A (x i)) := h x
    rw [LinearEquiv.conj_apply_apply, hEs, hP, hE]
  · apply E.injective
    change E (P (repeatedClass V n x)) = E (repeatedClass V n (fun i => A (x i)))
    rw [hE, ← hEs x, ← LinearEquiv.conj_apply_apply]
    exact h x

theorem repeatedTensorDimension_iff :
    repeatedTensorDimension.{u} ↔ Specifications.NamedMultifactor.tensorPowerDimension.{u} := by
  constructor
  · intro h V norm inner finite n hn
    let E := repeatedPresentationEquiv V n
    obtain ⟨hfinite, hdim, hA⟩ := h V n hn
    let : FiniteDimensional ℂ (RepeatedTensor V n) := hfinite
    refine ⟨E.finiteDimensional, E.finrank_eq.symm.trans hdim, ?_⟩
    intro A
    have hE := E.conj.toEquiv.existsUnique_congr (repeatedActionRule_iff_conjugated V n A)
    obtain ⟨P, hP, uniqueness⟩ := hE.mp (hA A)
    have hMap : hasPowerAction V n A (repeatedOperator V n A) := by
      intro x
      exact PiTensorProduct.map_tprod (fun _ : Fin n => A) x
    exact ⟨hMap, fun Q hQ => (uniqueness Q hQ).trans (uniqueness _ hMap).symm⟩
  · intro h V norm inner finite n hn
    let E := repeatedPresentationEquiv V n
    obtain ⟨hfinite, hdim, hA⟩ := h V n hn
    let : FiniteDimensional ℂ (Power V n) := hfinite
    refine ⟨E.symm.finiteDimensional, E.finrank_eq.trans hdim, ?_⟩
    intro A
    have hE := E.conj.toEquiv.existsUnique_congr (repeatedActionRule_iff_conjugated V n A)
    exact hE.mpr ⟨repeatedOperator V n A, (hA A).1, (hA A).2⟩

end Repeated

theorem multifactorFamilyQuotient_iff_directQuotient :
    Specifications.MultifactorFamilyQuotient.multifactorTensorConstruction.{u} ↔
      Specifications.multifactorTensorConstructionWithScalarActions.{u} := by
  change (severalFactorConstruction.{u} ∧ repeatedTensorDimension.{u}) ↔
    (Specifications.NamedMultifactor.severalFactorTensorConstruction.{u} ∧ Specifications.NamedMultifactor.tensorPowerDimension.{u})
  apply and_congr _ repeatedTensorDimension_iff
  constructor <;> intro h k hk H norm inner finite
  · obtain ⟨Φ, Ψ, hf, _, core, hp, hb⟩ := h k hk H
    exact ⟨Φ, Ψ, hf, core, hp, (completeProductFamily_iff H Φ core).mp hb⟩
  · obtain ⟨Φ, Ψ, hf, core, hp, hb⟩ := h k hk H
    have hs : quotientScalarLaws H :=
      ⟨fun c E => (classOf_explicit_scalar H c E).symm,
       elementaryClass_explicit_slot_scalar H⟩
    exact ⟨Φ, Ψ, hf, hs, core, hp, (completeProductFamily_iff H Φ core).mpr hb⟩

theorem multifactorFamilyQuotient :
    Specifications.MultifactorFamilyQuotient.multifactorTensorConstruction.{u} :=
  multifactorFamilyQuotient_iff_directQuotient.mpr multifactorTensorConstructionWithScalarActions


end NumStability.OperatorTheory

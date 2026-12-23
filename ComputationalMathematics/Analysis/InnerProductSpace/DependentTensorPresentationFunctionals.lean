/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.DependentTensorPresentationInnerProduct
import ComputationalMathematics.Analysis.InnerProductSpace.MixedTensorFunctionalEquivalence
import ComputationalMathematics.Analysis.Multilinear.ConjugateMultilinearEquivalence

/-!
# Functional realizations of the ordinary dependent tensor presentation

The literal tensor quotient with its original scalar actions identifies with
all conjugate-multilinear forms by the product of the slot pairings. Conjugating
the whole value gives all ordinary multilinear forms on the same factor inputs.
Their coefficients are recovered by evaluation on product-basis tuples.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability.PiTensorPresentation

open MultilinearForms

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, FiniteDimensional ℂ (H i)]

private def ordinarySlotEquiv (i : ι) : H i ≃ₗ[ℂ] ScalarTwist false (H i) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The all-conjugate realization uses the ordinary tensor of the given Hilbert factors. -/
private def ordinaryTensorFunctionalEquiv :
    PiTensorProduct ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ :=
  (PiTensorProduct.congr (ordinarySlotEquiv (H := H))).trans
    (LinearEquiv.ofBijective (mixedInnerTensorFunctional (H := H) (fun _ => true))
      (mixedInnerTensorFunctional_bijective (H := H) (fun _ => true)))

/-- This equivalence is exactly the all-conjugate map already used by the earlier proof. -/
private theorem ordinaryTensorFunctionalEquiv_eq_legacy :
    (ordinaryTensorFunctionalEquiv (H := H)).toLinearMap = conjugateInnerTensorFunctional := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  apply MultilinearMap.ext
  intro u
  change mixedInnerTensorFunctional (H := H) (fun _ => true)
      (PiTensorProduct.congr (ordinarySlotEquiv (H := H)) (PiTensorProduct.tprod ℂ x)) u =
    conjugateInnerTensorFunctional (PiTensorProduct.tprod ℂ x) u
  rw [PiTensorProduct.congr_tprod, conjugateInnerTensorFunctional_tprod]
  change mixedInnerTensorFunctional (H := H) (fun _ => true)
      (PiTensorProduct.tprod ℂ (s := fun i => ScalarTwist false (H i)) x) u = _
  simpa only [ite_true] using mixedInnerTensorFunctional_tprod (H := H) (fun _ => true) x u

variable [DecidableEq ι]

/-- Linear identification using the given untwisted literal quotient and all conjugate forms. -/
def conjugateFunctionalEquiv :
    Space ℂ H ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ :=
  (canonicalEquiv ℂ H).trans ordinaryTensorFunctionalEquiv

/-- It is precisely the existing evaluation map on the entire literal quotient. -/
theorem conjugateFunctionalEquiv_toLinearMap :
    (conjugateFunctionalEquiv (H := H)).toLinearMap =
      (conjugateInnerTensorFunctional (H := H)).comp (canonicalEquiv ℂ H).toLinearMap := by
  change (ordinaryTensorFunctionalEquiv (H := H)).toLinearMap.comp
    (canonicalEquiv ℂ H).toLinearMap = _
  rw [ordinaryTensorFunctionalEquiv_eq_legacy]

/-- The all-conjugate evaluation uses the original coefficient multiplication. -/
theorem conjugateFunctionalEquiv_project (E : Free ℂ H) (u : ∀ i, H i) :
    conjugateFunctionalEquiv (project ℂ H E) u =
      E.sum (fun x a => a * ∏ i, inner ℂ (u i) (x i)) := by
  change (conjugateFunctionalEquiv (H := H)).toLinearMap (project ℂ H E) u = _
  rw [conjugateFunctionalEquiv_toLinearMap]
  simp [Finsupp.sum, sum_apply, conjugateInnerTensorFunctional_tprod, smul_eq_mul]

/-- Whole-value conjugation gives the ordinary multilinear representative formula. -/
theorem conjugateFunctionalEquiv_project_conj (E : Free ℂ H) (u : ∀ i, H i) :
    star (conjugateFunctionalEquiv (project ℂ H E) u) =
      E.sum (fun x a => star a * ∏ i, inner ℂ (x i) (u i)) := by
  rw [conjugateFunctionalEquiv_project]
  have hconj (x : ∀ i, H i) (i : ι) :
      star (inner ℂ (u i) (x i)) = inner ℂ (x i) (u i) :=
    inner_conj_symm _ _
  simp only [Finsupp.sum, star_sum, star_mul, star_prod, hconj, mul_comm]

/-- Whole-value conjugation identifies the same quotient with all ordinary multilinear forms. -/
def multilinearFunctionalEquiv :
    Space ℂ H ≃ₛₗ[starRingEnd ℂ] MultilinearMap (RingHom.id ℂ) H ℂ :=
  conjugateFunctionalEquiv.trans conjugateMultilinearEquiv

/-- The two identifications differ by whole-value conjugation on the original factor inputs. -/
theorem multilinearFunctionalEquiv_apply (q : Space ℂ H) (u : ∀ i, H i) :
    multilinearFunctionalEquiv q u = star (conjugateFunctionalEquiv q u) := rfl

/-- The ordinary multilinear realization conjugates the original coefficients. -/
theorem multilinearFunctionalEquiv_project (E : Free ℂ H) (u : ∀ i, H i) :
    multilinearFunctionalEquiv (project ℂ H E) u =
      E.sum (fun x a => star a * ∏ i, inner ℂ (x i) (u i)) :=
  conjugateFunctionalEquiv_project_conj E u

/-- Evaluating the actual functional is pairing the original elementary class with its tensor. -/
theorem conjugateFunctionalEquiv_apply_eq_pairing (q : Space ℂ H) (x : ∀ i, H i) :
    conjugateFunctionalEquiv q x =
      (productInnerCore (H := H)).inner (project ℂ H (symbol ℂ H x)) q := by
  obtain ⟨E, rfl⟩ := (PiTensorPresentation.relationSpan ℂ H).mkQ_surjective q
  change conjugateFunctionalEquiv (project ℂ H E) x =
    (productInnerCore (H := H)).inner (project ℂ H (symbol ℂ H x)) (project ℂ H E)
  rw [conjugateFunctionalEquiv_project, productInnerCore_project]
  classical
  rw [show symbol ℂ H x = Finsupp.single x 1 from rfl, Finsupp.sum_single_index]
  · simp [Finsupp.sum]
  · simp [Finsupp.sum]

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance : NormedAddCommGroup (Space ℂ H) := (productInnerCore (H := H)).toNormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance : InnerProductSpace ℂ (Space ℂ H) :=
  InnerProductSpace.ofCore (productInnerCore (H := H)).toCore

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- Finite product index obtained by enumerating the possible choices in each slot. -/
local instance localDependentTensorPresentationFunctionalsFintypeForall : Fintype (∀ i, κ i) :=
  @Pi.instFintype ι κ (Classical.decEq ι) ‹Fintype ι› ‹∀ i, Fintype (κ i)›

/-- The coefficient of an arbitrary form in product coordinates is its value on that basis tuple. -/
theorem conjugateFunctionalEquiv_basis_coefficient (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i))
    (q : Space ℂ H) (p : ∀ i, κ i) :
    (productOrthonormalBasis e).repr q p =
      conjugateFunctionalEquiv q (fun i => e i (p i)) := by
  rw [OrthonormalBasis.repr_apply_apply, productOrthonormalBasis_apply]
  exact (conjugateFunctionalEquiv_apply_eq_pairing q _).symm

/-- Every conjugate-multilinear form has the actual product-basis coefficient expansion. -/
theorem conjugateFunctionalEquiv_basis_expansion (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i))
    (F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ) (x : ∀ i, H i) :
    F x = ∑ p : (∀ i, κ i), F (fun i => e i (p i)) *
      ∏ i, inner ℂ (x i) (e i (p i)) := by
  obtain ⟨q, rfl⟩ := (conjugateFunctionalEquiv (H := H)).surjective F
  let b := productOrthonormalBasis e
  have hsum := congrArg (fun t : Space ℂ H => conjugateFunctionalEquiv t x) (b.sum_repr q)
  symm
  calc
    _ = ∑ p, b.repr q p * conjugateFunctionalEquiv (b p) x := by
      apply Finset.sum_congr rfl
      intro p _
      change _ = (productOrthonormalBasis e).repr q p *
        conjugateFunctionalEquiv ((productOrthonormalBasis e) p) x
      rw [conjugateFunctionalEquiv_basis_coefficient, productOrthonormalBasis_apply,
        conjugateFunctionalEquiv_project]
      classical
      simp [symbol, Finsupp.sum_single_index]
    _ = conjugateFunctionalEquiv (∑ p, b.repr q p • b p) x := by
      simp [map_sum, sum_apply, smul_eq_mul]
    _ = _ := hsum

omit [DecidableEq ι] [∀ i, FiniteDimensional ℂ (H i)] in
/-- Those expansion coefficients are the only possible coefficients. -/
theorem conjugateFunctionalEquiv_basis_expansion_unique (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i))
    (F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ)
    (c : (∀ i, κ i) → ℂ)
    (hc : ∀ x : ∀ i, H i, F x = ∑ p : (∀ i, κ i), c p *
      ∏ i, inner ℂ (x i) (e i (p i))) (p : ∀ i, κ i) :
    c p = F (fun i => e i (p i)) := by
  classical
  rw [hc]
  symm
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i :=
      not_forall.mp (fun h => hqp (funext h).symm)
    have hz : (∏ j, inner ℂ (e j (p j)) (e j (q j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [OrthonormalBasis.inner_eq_ite]
      simp [hi]
    simp [hz]
  · simp

end NumStability.PiTensorPresentation

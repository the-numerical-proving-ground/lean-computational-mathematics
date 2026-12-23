/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.MixedTensorFunctionals
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Representation of mixed semilinear functionals by tensors

The representing factors have the complementary scalar actions. Transporting
basis coefficients leaves each basis vector on its original carrier, so the
tensor and evaluation bases pair by the Kronecker delta. The resulting
linear equivalence is valid for every finite dependent family of finite
complex inner product spaces.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability.MultilinearForms

private def mixedScalarEquiv (b : Bool) : ℂ ≃+* ℂ :=
  if b then starRingAut else RingEquiv.refl ℂ

private theorem mixedScalarEquiv_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Bool) (a : ℂ) (x : V) :
    (show V from (mixedScalarEquiv b a) • (show ScalarTwist b V from x)) = a • x := by
  change mixedSlotScalar b (mixedScalarEquiv b a) • x = a • x
  cases b <;> simp [mixedSlotScalar, mixedScalarEquiv]

private def mixedTwistBasis {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Bool) (basis : Module.Basis ι ℂ V) : Module.Basis ι ℂ (ScalarTwist b V) :=
  @Module.Basis.mapCoeffs ι ℂ V _ _ _ basis ℂ _
    (inferInstance : Module ℂ (ScalarTwist b V)) (mixedScalarEquiv b) (mixedScalarEquiv_smul b)

private theorem mixedTwistBasis_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Bool) (basis : Module.Basis ι ℂ V) (i : ι) :
    (show V from mixedTwistBasis b basis i) = basis i := by
  exact @Module.Basis.mapCoeffs_apply ι ℂ V _ _ _ basis ℂ _
    (inferInstance : Module ℂ (ScalarTwist b V)) (mixedScalarEquiv b) (mixedScalarEquiv_smul b) i

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, FiniteDimensional ℂ (H i)]

/-- The actual product of the mixed slot pairings represents every bundled functional uniquely. -/
theorem mixedInnerTensorFunctional_bijective (conjugate : ι → Bool) :
    Function.Bijective (mixedInnerTensorFunctional (H := H) conjugate) := by
  classical
  let ιF := fun i => Fin (Module.finrank ℂ (H i))
  let b (i : ι) := stdOrthonormalBasis ℂ (H i)
  let sourceBasis (i : ι) := mixedTwistBasis (!conjugate i) (b i).toBasis
  let evalBasis (i : ι) := mixedTwistBasis (conjugate i) (b i).toBasis
  let tensorBasis := Basis.piTensorProduct sourceBasis
  let functionalsBasis := Basis.multilinearMap evalBasis (Module.Basis.singleton (Fin 1) ℂ)
  let F := mixedInnerTensorFunctional (H := H) conjugate
  have pairing (x y : ∀ i, ιF i) :
      F (tensorBasis x) (fun i => evalBasis i (y i)) = if x = y then 1 else 0 := by
    rw [show tensorBasis x = PiTensorProduct.tprod ℂ (fun i => sourceBasis i (x i)) from
      Basis.piTensorProduct_apply sourceBasis x]
    have hsource (i : ι) : (show H i from sourceBasis i (x i)) = b i (x i) := by
      simpa only [sourceBasis, OrthonormalBasis.coe_toBasis] using
        mixedTwistBasis_apply (!conjugate i) (b i).toBasis (x i)
    have heval (i : ι) : (show H i from evalBasis i (y i)) = b i (y i) := by
      simpa only [evalBasis, OrthonormalBasis.coe_toBasis] using
        mixedTwistBasis_apply (conjugate i) (b i).toBasis (y i)
    rw [show F (PiTensorProduct.tprod ℂ (s := fun i => ScalarTwist (!conjugate i) (H i))
                    (fun i => sourceBasis i (x i))) (fun i => evalBasis i (y i)) =
        ∏ i, if conjugate i then
          inner ℂ (show H i from evalBasis i (y i)) (show H i from sourceBasis i (x i))
        else inner ℂ (show H i from sourceBasis i (x i)) (show H i from evalBasis i (y i)) from
      mixedInnerTensorFunctional_tprod (H := H) conjugate _ _]
    simp only [hsource, heval]
    have hinner (i : ι) :
        (if conjugate i then inner ℂ (b i (y i)) (b i (x i))
          else inner ℂ (b i (x i)) (b i (y i))) =
        if x i = y i then 1 else 0 := by
      by_cases h : x i = y i
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hinner]
    by_cases h : x = y
    · subst y
      simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h'
        exact h (funext h')
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hs : Function.Surjective F := by
    intro g
    refine ⟨∑ i : ∀ j, ιF j, g (fun j => evalBasis j (i j)) • tensorBasis i, ?_⟩
    apply Module.Basis.ext_multilinear evalBasis
    intro i
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, pairing]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  let := tensorBasis.finiteDimensional_of_finite
  let := functionalsBasis.finiteDimensional_of_finite
  have hdim :
      Module.finrank ℂ (PiTensorProduct ℂ (fun i => ScalarTwist (!conjugate i) (H i))) =
      Module.finrank ℂ (MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ) := by
    rw [Module.finrank_eq_card_basis tensorBasis, Module.finrank_eq_card_basis functionalsBasis]
    simp [Fintype.card_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

variable [DecidableEq ι]

/-- The literal mixed tensor quotient represents every bundled mixed functional. -/
def mixedTensorQuotientFunctionalEquiv (conjugate : ι → Bool) :
    PiTensorPresentation.Space ℂ (fun i => ScalarTwist (!conjugate i) (H i))
      ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ :=
  (PiTensorPresentation.canonicalEquiv ℂ
    (fun i => ScalarTwist (!conjugate i) (H i))).trans
      (LinearEquiv.ofBijective _ (mixedInnerTensorFunctional_bijective conjugate))

/-- The equivalence uses the original representative evaluation map. -/
theorem mixedTensorQuotientFunctionalEquiv_apply
    (conjugate : ι → Bool)
    (q : PiTensorPresentation.Space ℂ (fun i => ScalarTwist (!conjugate i) (H i))) :
    mixedTensorQuotientFunctionalEquiv conjugate q =
      mixedTensorQuotientFunctional conjugate q := rfl

/-- Every original-coordinate mixed functional has a unique representing class. -/
theorem existsUnique_mixedLiteralFunctional (conjugate : ι → Bool)
    (f : (∀ i, H i) → ℂ) (hf : IsMixedSemilinear conjugate f) :
    ∃! q : PiTensorPresentation.Space ℂ (fun i => ScalarTwist (!conjugate i) (H i)),
      ∀ u : ∀ i, H i, mixedTensorQuotientFunctional conjugate q u = f u := by
  obtain ⟨g, hg⟩ := (isMixedSemilinear_iff_exists_multilinearMap conjugate f).mp hf
  let e := mixedTensorQuotientFunctionalEquiv (H := H) conjugate
  have he (u : ∀ i, H i) : mixedTensorQuotientFunctional conjugate (e.symm g) u = f u := by
    rw [← mixedTensorQuotientFunctionalEquiv_apply]
    have hu := congrArg (fun F => F u) (e.apply_symm_apply g)
    exact hu.trans (hg u)
  refine ⟨e.symm g, he, fun q hq => ?_⟩
  apply e.injective
  ext u
  exact (hq u).trans (he u).symm

end NumStability.MultilinearForms

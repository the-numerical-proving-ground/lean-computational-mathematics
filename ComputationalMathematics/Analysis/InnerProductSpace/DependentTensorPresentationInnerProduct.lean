/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Analysis.TensorProduct.DependentPresentation

/-!
# Definite product pairing on a dependent tensor presentation

The literal finite-sum quotient inherits its product pairing from the canonical
indexed tensor product. Its coordinate isometry uses any given orthonormal
factor bases and sends the projected elementary tuples to the product basis.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability.PiTensorPresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, FiniteDimensional ℂ (H i)]

-- This is the coordinate index instance used by the indexed tensor pairing.
/-- Finite product index obtained by enumerating the possible choices in each slot. -/
local instance localFintypeForall {κ : ι → Type*} [∀ i, Fintype (κ i)] : Fintype (∀ i, κ i) :=
  @Pi.instFintype ι κ (Classical.decEq ι) ‹Fintype ι› ‹∀ i, Fintype (κ i)›

/-- The definite product pairing on the original several-factor quotient. -/
@[instance_reducible] def productInnerCore : InnerProductSpace.Core ℂ (Space ℂ H) where
  inner s t := PiTensorProduct.productInner (canonicalEquiv ℂ H s) (canonicalEquiv ℂ H t)
  conj_inner_symm s t := (PiTensorProduct.productInnerCore (M := H)).conj_inner_symm _ _
  re_inner_nonneg s := (PiTensorProduct.productInnerCore (M := H)).re_inner_nonneg _
  add_left s t v := by
    rw [map_add]
    exact (PiTensorProduct.productInnerCore (M := H)).add_left _ _ _
  smul_left s t a := by
    rw [map_smul]
    exact (PiTensorProduct.productInnerCore (M := H)).smul_left _ _ _
  definite s hs := by
    apply (canonicalEquiv ℂ H).map_eq_zero_iff.mp
    exact (PiTensorProduct.productInnerCore (M := H)).definite _ hs

/-- On elementary classes, the pairing is the product of the original slot pairings. -/
theorem productInnerCore_symbol (x y : ∀ i, H i) :
    (productInnerCore (H := H)).inner (project ℂ H (symbol ℂ H x))
      (project ℂ H (symbol ℂ H y)) = ∏ i, inner ℂ (x i) (y i) := by
  change PiTensorProduct.productInner (canonicalEquiv ℂ H (project ℂ H (symbol ℂ H x)))
    (canonicalEquiv ℂ H (project ℂ H (symbol ℂ H y))) = _
  rw [canonicalEquiv_symbol, canonicalEquiv_symbol]
  exact PiTensorProduct.productInner_tprod x y

/-- The actual core pairs arbitrary quotient representatives by a double finite sum. -/
theorem productInnerCore_project (E D : Free ℂ H) :
    (productInnerCore (H := H)).inner (project ℂ H E) (project ℂ H D) =
      E.sum (fun x a => D.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i))) := by
  change PiTensorProduct.productInner
    (canonicalEquiv ℂ H (project ℂ H E)) (canonicalEquiv ℂ H (project ℂ H D)) = _
  rw [PiTensorPresentation.canonicalEquiv_project, PiTensorPresentation.canonicalEquiv_project]
  simp only [PiTensorProduct.productInner, PiTensorProduct.innerWithBasis, Finsupp.sum,
    map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    PiTensorProduct.orthonormalCoordinates_inner_tprod, mul_assoc]
  simp_rw [Finset.mul_sum, starRingEnd_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

omit [Fintype ι] [∀ i, FiniteDimensional ℂ (H i)] in
/-- Every quotient representative is its original finite linear sum of projected generators. -/
theorem project_eq_sum (E : Free ℂ H) :
    project ℂ H E = E.sum (fun x a => a • project ℂ H (symbol ℂ H x)) := by
  classical
  calc
    project ℂ H E = project ℂ H (E.sum Finsupp.single) := by rw [Finsupp.sum_single]
    _ = _ := by
      simp only [Finsupp.sum, map_sum, symbol, ← map_smul, Finsupp.smul_single_one]

/-- The prescribed elementary law determines the product pairing on all quotient classes. -/
theorem productInnerCore_unique
    (B : Space ℂ H →ₛₗ[starRingEnd ℂ] Space ℂ H →ₗ[ℂ] ℂ)
    (hB : ∀ x y : ∀ i, H i,
      B (project ℂ H (symbol ℂ H x)) (project ℂ H (symbol ℂ H y)) =
        ∏ i, inner ℂ (x i) (y i))
    (s t : Space ℂ H) :
    B s t = (productInnerCore (H := H)).inner s t := by
  obtain ⟨E, rfl⟩ := (relationSpan ℂ H).mkQ_surjective s
  obtain ⟨D, rfl⟩ := (relationSpan ℂ H).mkQ_surjective t
  change B (project ℂ H E) (project ℂ H D) =
    (productInnerCore (H := H)).inner (project ℂ H E) (project ℂ H D)
  rw [productInnerCore_project, project_eq_sum E, project_eq_sum D]
  simp only [Finsupp.sum, map_sum, map_smulₛₗ, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hB, Finset.mul_sum, starRingEnd_apply,
    RingHom.id_apply, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- The representative formula is independent of each representative in its own class. -/
theorem productInnerCore_project_eq (E E' D D' : Free ℂ H)
    (hE : E - E' ∈ relationSpan ℂ H)
    (hD : D - D' ∈ relationSpan ℂ H) :
    E.sum (fun x a => D.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i))) =
      E'.sum (fun x a => D'.sum (fun y b => star a * b * ∏ i, inner ℂ (x i) (y i))) := by
  rw [← productInnerCore_project, ← productInnerCore_project]
  exact congrArg₂ (productInnerCore (H := H)).inner
    ((Submodule.Quotient.eq _).mpr hE) ((Submodule.Quotient.eq _).mpr hD)

section Coordinates

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

private def productCoordinateLinear (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i)) :
    Space ℂ H ≃ₗ[ℂ] EuclideanSpace ℂ (∀ i, κ i) :=
  (canonicalEquiv ℂ H).trans (PiTensorProduct.orthonormalCoordinates (M := H) (κ := κ) e)

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance : NormedAddCommGroup (Space ℂ H) := (productInnerCore (H := H)).toNormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance : InnerProductSpace ℂ (Space ℂ H) :=
  InnerProductSpace.ofCore (productInnerCore (H := H)).toCore

set_option backward.isDefEq.respectTransparency false in
/-- The same Hilbert quotient has complete product coordinates for any complete slot bases. -/
def productCoordinates (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i)) :
    Space ℂ H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, κ i) where
  toLinearEquiv := productCoordinateLinear e
  norm_map' s := by
    change ‖PiTensorProduct.orthonormalCoordinates e (canonicalEquiv ℂ H s)‖ = ‖s‖
    simp only [@norm_eq_sqrt_re_inner ℂ]
    change Real.sqrt (inner ℂ (PiTensorProduct.orthonormalCoordinates e (canonicalEquiv ℂ H s))
      (PiTensorProduct.orthonormalCoordinates e (canonicalEquiv ℂ H s))).re =
      Real.sqrt (PiTensorProduct.productInner (canonicalEquiv ℂ H s) (canonicalEquiv ℂ H s)).re
    simpa only [PiTensorProduct.innerWithBasis] using
      congrArg (fun z : ℂ => Real.sqrt z.re)
        (PiTensorProduct.productInner_eq_innerWithBasis e
          (canonicalEquiv ℂ H s) (canonicalEquiv ℂ H s)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The product basis on the literal carrier for any supplied factor bases. -/
def productOrthonormalBasis (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i)) :
    OrthonormalBasis (∀ i, κ i) ℂ (Space ℂ H) :=
  OrthonormalBasis.ofRepr (productCoordinates e)

set_option backward.isDefEq.respectTransparency false in
/-- Every product basis vector is the prescribed ordinary tensor class. -/
theorem productOrthonormalBasis_apply (e : ∀ i, OrthonormalBasis (κ i) ℂ (H i))
    (p : ∀ i, κ i) :
    productOrthonormalBasis e p =
      project ℂ H (symbol ℂ H (fun i => e i (p i))) := by
  classical
  rw [productOrthonormalBasis, OrthonormalBasis.coe_ofRepr]
  apply (productCoordinates e).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change EuclideanSpace.single p (1 : ℂ) =
    PiTensorProduct.orthonormalCoordinates e
      (canonicalEquiv ℂ H (project ℂ H (symbol ℂ H (fun i => e i (p i)))))
  rw [canonicalEquiv_symbol]
  ext q
  rw [PiTensorProduct.orthonormalCoordinates_tprod_apply]
  rw [PiLp.single_apply]
  by_cases hpq : q = p
  · subst q
    simp
  · obtain ⟨i, hi⟩ : ∃ i, q i ≠ p i := not_forall.mp (fun h => hpq (funext h))
    rw [ite_eq_right hpq]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.inner_eq_ite]
    simp [hi]

end Coordinates

end NumStability.PiTensorPresentation

/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.AdditiveMap
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorNonvanishing

/-!
# Additive maps on the full symmetry spans

The normalized Leibniz identities preserve the full arbitrary-vector exterior and symmetric spans and define their actual subtype restrictions. The exterior restriction acts on every independent factor eigenvector wedge by the sum of the given eigenvalues. Its prescribed normalized wedge is nonzero, including when the eigenvalues repeat or vanish.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
section Algebra
variable [AddCommGroup H] [Module ℂ H]

/-- The additive map preserves every vector in the full symmetric span. -/
theorem additiveMap_mem_span_normalizedSymmetricTensor (A : H →ₗ[ℂ] H)
    (t : PiTensorProduct ℂ (fun _ : ι => H))
    (ht : t ∈ Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))) :
    additiveMap A t ∈ Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x,rfl⟩ := ht
    rw [additiveMap_normalizedSymmetricTensor]
    exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span (Set.mem_range_self _))
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hxi hyi => rw [map_add]; exact Submodule.add_mem _ hxi hyi
  | smul c x hx hxi => rw [map_smul]; exact Submodule.smul_mem _ c hxi

/-- The additive map preserves every vector in the full exterior span. -/
theorem additiveMap_mem_span_normalizedAlternatingTensor (A : H →ₗ[ℂ] H)
    (t : PiTensorProduct ℂ (fun _ : ι => H))
    (ht : t ∈ Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))) :
    additiveMap A t ∈ Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x,rfl⟩ := ht
    rw [additiveMap_normalizedAlternatingTensor]
    exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span (Set.mem_range_self _))
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hxi hyi => rw [map_add]; exact Submodule.add_mem _ hxi hyi
  | smul c x hx hxi => rw [map_smul]; exact Submodule.smul_mem _ c hxi

/-- The genuine additive exterior restriction, on the entire actual normalized span. -/
def additiveExteriorMap (A : H →ₗ[ℂ] H) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) :=
  (additiveMap A).restrict (additiveMap_mem_span_normalizedAlternatingTensor A)

/-- The genuine additive symmetric restriction, on the entire actual normalized span. -/
def additiveSymmetricMap (A : H →ₗ[ℂ] H) :
    Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) :=
  (additiveMap A).restrict (additiveMap_mem_span_normalizedSymmetricTensor A)

/-- The exterior restriction has exactly the ambient additive action. -/
@[simp] theorem coe_additiveExteriorMap (A : H →ₗ[ℂ] H)
    (v : Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))) :
    (additiveExteriorMap A v : PiTensorProduct ℂ (fun _ : ι => H)) = additiveMap A v := rfl

/-- The symmetric restriction has exactly the ambient additive action. -/
@[simp] theorem coe_additiveSymmetricMap (A : H →ₗ[ℂ] H)
    (v : Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))) :
    (additiveSymmetricMap A v : PiTensorProduct ℂ (fun _ : ι => H)) = additiveMap A v := rfl

/-- The actual normalized wedge satisfies the prescribed additive eigen-equation. -/
theorem additiveExteriorMap_eigen_equation (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (hA : ∀ i, A (x i) = α i • x i) :
    additiveExteriorMap A (normalizedExteriorVector x) =
      (∑ i,α i) • normalizedExteriorVector x := by
  apply Subtype.ext
  change additiveMap A (normalizedAlternatingTensor ι H x) =
    (∑ i,α i) • normalizedAlternatingTensor ι H x
  rw [additiveMap_normalizedAlternatingTensor,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA i]
  change (normalizedAlternatingTensor ι H).toMultilinearMap
    (Function.update x i (α i • x i)) = _
  rw [MultilinearMap.map_update_smul,Function.update_eq_self]
  rfl

end Algebra
section Hilbert
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Independent eigenvectors give the specified nonzero wedge with the sum eigenvalue. -/
theorem additiveExteriorMap_normalizedEigenvector (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (hx : LinearIndependent ℂ x) (hA : ∀ i, A (x i) = α i • x i) :
    normalizedExteriorVector x ≠ 0 ∧
      additiveExteriorMap A (normalizedExteriorVector x) =
        (∑ i,α i) • normalizedExteriorVector x := by
  refine ⟨?_,additiveExteriorMap_eigen_equation A α x hA⟩
  intro hzero
  exact normalizedAlternatingTensor_ne_zero x hx (congrArg Subtype.val hzero)

end Hilbert
end PiTensorProduct

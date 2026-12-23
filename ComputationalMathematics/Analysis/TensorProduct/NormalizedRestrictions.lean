/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedNaturality
import ComputationalMathematics.Analysis.TensorProduct.SymmetryOperators

/-!
# Tensor maps restricted to the full normalized spans

The factorwise tensor map preserves the full arbitrary-vector exterior and
symmetric spans. Restricting its domain and codomain gives actual linear
maps of those subspaces, with the unchanged normalized product action and
exact ambient inclusion identities. The normalized generators span each
subtype, so these actions determine the restrictions uniquely.
-/

set_option autoImplicit false
noncomputable section
namespace PiTensorProduct
variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

/-- Applying one linear map to all factors preserves the full exterior span. -/
theorem map_mem_span_normalizedAlternatingTensor (A : H →ₗ[ℂ] K)
    (t : PiTensorProduct ℂ (fun _ : ι => H))
    (ht : t ∈ Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))) :
    map (fun _ : ι => A) t ∈ Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K)) := by
  have h := Submodule.mem_map_of_mem (f := map (fun _ : ι => A)) ht
  rw [map_span_normalizedAlternatingTensor] at h
  exact Submodule.span_mono (Set.range_comp_subset_range
    (fun x : ι → H => fun i => A (x i)) (normalizedAlternatingTensor ι K)) h

/-- Applying one linear map to all factors preserves the full symmetric span. -/
theorem map_mem_span_normalizedSymmetricTensor (A : H →ₗ[ℂ] K)
    (t : PiTensorProduct ℂ (fun _ : ι => H))
    (ht : t ∈ Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))) :
    map (fun _ : ι => A) t ∈ Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K)) := by
  have h := Submodule.mem_map_of_mem (f := map (fun _ : ι => A)) ht
  rw [map_span_normalizedSymmetricTensor] at h
  exact Submodule.span_mono (Set.range_comp_subset_range
    (fun x : ι → H => fun i => A (x i)) (normalizedSymmetricTensor ι K)) h

/-- A wedge regarded as a vector in the alternating subspace. -/
def normalizedExteriorVector (x : ι → H) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) :=
  ⟨normalizedAlternatingTensor ι H x, Submodule.subset_span (Set.mem_range_self x)⟩

/-- A symmetric product regarded as a vector in the symmetric subspace. -/
def normalizedSymmetricVector (x : ι → H) :
    Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) :=
  ⟨normalizedSymmetricTensor ι H x, Submodule.subset_span (Set.mem_range_self x)⟩

/-- The genuine restriction of the factorwise tensor map to the full exterior spans. -/
def exteriorTensorMap (A : H →ₗ[ℂ] K) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K)) :=
  (map (fun _ : ι => A)).restrict (map_mem_span_normalizedAlternatingTensor A)

/-- The genuine restriction of the factorwise tensor map to the full symmetric spans. -/
def symmetricTensorMap (A : H →ₗ[ℂ] K) :
    Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K)) :=
  (map (fun _ : ι => A)).restrict (map_mem_span_normalizedSymmetricTensor A)

@[simp] theorem coe_exteriorTensorMap (A : H →ₗ[ℂ] K)
    (v : Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))) :
    (exteriorTensorMap A v : PiTensorProduct ℂ (fun _ : ι => K)) = map (fun _ : ι => A) v := rfl

@[simp] theorem coe_symmetricTensorMap (A : H →ₗ[ℂ] K)
    (v : Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))) :
    (symmetricTensorMap A v : PiTensorProduct ℂ (fun _ : ι => K)) = map (fun _ : ι => A) v := rfl

/-- The subtype exterior action keeps the exact normalized vector and factor order. -/
@[simp] theorem exteriorTensorMap_vector (A : H →ₗ[ℂ] K) (x : ι → H) :
    exteriorTensorMap A (normalizedExteriorVector x) =
      normalizedExteriorVector (fun i => A (x i)) :=
  Subtype.ext (map_normalizedAlternatingTensor A x)

/-- The subtype symmetric action keeps the exact normalized vector and factor order. -/
@[simp] theorem symmetricTensorMap_vector (A : H →ₗ[ℂ] K) (x : ι → H) :
    symmetricTensorMap A (normalizedSymmetricVector x) =
      normalizedSymmetricVector (fun i => A (x i)) :=
  Subtype.ext (map_normalizedSymmetricTensor A x)

/-- The normalized exterior vectors span the ENTIRE actual subtype. -/
theorem span_normalizedExteriorVector :
    Submodule.span ℂ (Set.range (normalizedExteriorVector (ι := ι) (H := H))) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff _ (fun x =>
    Submodule.subset_span (Set.mem_range_self x))).mpr rfl

/-- The normalized symmetric vectors span the ENTIRE actual subtype. -/
theorem span_normalizedSymmetricVector :
    Submodule.span ℂ (Set.range (normalizedSymmetricVector (ι := ι) (H := H))) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff _ (fun x =>
    Submodule.subset_span (Set.mem_range_self x))).mpr rfl

/-- The exterior restriction is the unique consistent extension of its full generator action. -/
theorem exteriorTensorMap_existsUnique (A : H →ₗ[ℂ] K) :
    ∃! Q : Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K)),
      ∀ x : ι → H, Q (normalizedExteriorVector x) = normalizedExteriorVector (fun i => A (x i)) := by
  refine ⟨exteriorTensorMap A, exteriorTensorMap_vector A, ?_⟩
  intro Q hQ
  exact LinearMap.ext_on_range span_normalizedExteriorVector
    (fun x => (hQ x).trans (exteriorTensorMap_vector A x).symm)

/-- The symmetric restriction is the unique consistent extension of its full generator action. -/
theorem symmetricTensorMap_existsUnique (A : H →ₗ[ℂ] K) :
    ∃! Q : Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K)),
      ∀ x : ι → H, Q (normalizedSymmetricVector x) = normalizedSymmetricVector (fun i => A (x i)) := by
  refine ⟨symmetricTensorMap A, symmetricTensorMap_vector A, ?_⟩
  intro Q hQ
  exact LinearMap.ext_on_range span_normalizedSymmetricVector
    (fun x => (hQ x).trans (symmetricTensorMap_vector A x).symm)

/-- Factorwise tensor maps intertwine the fixed alternating symmetry operators. -/
theorem map_comp_tensorAntisymmetrizer (A : H →ₗ[ℂ] K) :
    (map (fun _ : ι => A)).comp (tensorAntisymmetrizer ι H) =
      (tensorAntisymmetrizer ι K).comp (map (fun _ : ι => A)) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorAntisymmetrizer_tprod, map_smul, map_tprod, map_normalizedAlternatingTensor]

/-- Factorwise tensor maps intertwine the fixed symmetric symmetry operators. -/
theorem map_comp_tensorSymmetrizer (A : H →ₗ[ℂ] K) :
    (map (fun _ : ι => A)).comp (tensorSymmetrizer ι H) =
      (tensorSymmetrizer ι K).comp (map (fun _ : ι => A)) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorSymmetrizer_tprod, map_smul, map_tprod, map_normalizedSymmetricTensor]

/-- Inclusion of the exterior restriction is exactly the full ambient tensor map. -/
theorem exteriorTensorMap_subtype (A : H →ₗ[ℂ] K) :
    (Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K))).subtype.comp
      (exteriorTensorMap A) =
    (map (fun _ : ι => A)).comp
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))).subtype := rfl

/-- Inclusion of the symmetric restriction is exactly the full ambient tensor map. -/
theorem symmetricTensorMap_subtype (A : H →ₗ[ℂ] K) :
    (Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K))).subtype.comp
      (symmetricTensorMap A) =
    (map (fun _ : ι => A)).comp
      (Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))).subtype := rfl

/-- A genuine factor equivalence induces an equivalence of the full exterior spans. -/
def exteriorTensorEquiv (e : H ≃ₗ[ℂ] K) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) ≃ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K)) :=
  LinearEquiv.ofLinearMap (exteriorTensorMap e.toLinearMap) (exteriorTensorMap e.symm.toLinearMap)
    (by apply LinearMap.ext_on_range span_normalizedExteriorVector; intro x; simp)
    (by apply LinearMap.ext_on_range span_normalizedExteriorVector; intro x; simp)

/-- A genuine factor equivalence induces an equivalence of the full symmetric spans. -/
def symmetricTensorEquiv (e : H ≃ₗ[ℂ] K) :
    Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) ≃ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K)) :=
  LinearEquiv.ofLinearMap (symmetricTensorMap e.toLinearMap) (symmetricTensorMap e.symm.toLinearMap)
    (by apply LinearMap.ext_on_range span_normalizedSymmetricVector; intro x; simp)
    (by apply LinearMap.ext_on_range span_normalizedSymmetricVector; intro x; simp)

@[simp] theorem exteriorTensorEquiv_vector (e : H ≃ₗ[ℂ] K) (x : ι → H) :
    exteriorTensorEquiv e (normalizedExteriorVector x) = normalizedExteriorVector (fun i => e (x i)) :=
  exteriorTensorMap_vector e.toLinearMap x

@[simp] theorem symmetricTensorEquiv_vector (e : H ≃ₗ[ℂ] K) (x : ι → H) :
    symmetricTensorEquiv e (normalizedSymmetricVector x) = normalizedSymmetricVector (fun i => e (x i)) :=
  symmetricTensorMap_vector e.toLinearMap x

end PiTensorProduct

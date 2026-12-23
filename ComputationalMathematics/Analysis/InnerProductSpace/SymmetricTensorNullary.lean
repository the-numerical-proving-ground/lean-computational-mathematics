/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorSpan
import ComputationalMathematics.Analysis.TensorProduct.NullaryEigenvector

/-!
# The nullary symmetric tensor unit

The normalized symmetric product of an empty family is its actual elementary
tensor, which is the scalar unit under the canonical equivalence. Its span is
the whole nullary tensor space. The multiplicity-normalized empty sorted family
is orthonormal and spans this space, whose complex dimension is one.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Nullary symmetrization retains exactly the actual elementary tensor unit. -/
theorem normalizedSymmetricTensor_nullary (x : Fin 0 → H) :
    normalizedSymmetricTensor (Fin 0) H x = tprod ℂ x := by
  rw [normalizedSymmetricTensor_apply]
  simp

/-- Every nullary tensor is a scalar multiple of the actual symmetric unit. -/
theorem span_normalizedSymmetricTensor_nullary :
    Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin 0) H)) = ⊤ := by
  apply top_unique
  intro x _
  let u : Fin 0 → H := fun i => Fin.elim0 i
  have hx : x = (isEmptyEquiv (Fin 0) x) • tprod ℂ u := by
    rw [← NumStability.nullary_scalar_tensor]
    exact ((isEmptyEquiv (Fin 0)).symm_apply_apply x).symm
  rw [hx, ← normalizedSymmetricTensor_nullary]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)

/-- The nullary symmetric span has scalar dimension one, including a zero factor space. -/
theorem finrank_span_normalizedSymmetricTensor_nullary :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range (normalizedSymmetricTensor (Fin 0) H))) = 1 := by
  rw [span_normalizedSymmetricTensor_nullary]
  calc
    Module.finrank ℂ (↥(⊤ : Submodule ℂ (PiTensorProduct ℂ (fun _ : Fin 0 => H)))) =
        Module.finrank ℂ (PiTensorProduct ℂ (fun _ : Fin 0 => H)) :=
      (Submodule.topEquiv : (⊤ : Submodule ℂ (PiTensorProduct ℂ (fun _ : Fin 0 => H))) ≃ₗ[ℂ] _).finrank_eq
    _ = Module.finrank ℂ ℂ := (isEmptyEquiv (Fin 0) (s := fun _ => H)).finrank_eq
    _ = 1 := Module.finrank_self ℂ

/-- There is exactly one nondecreasing empty label tuple, even with zero labels. -/
theorem card_monotone_tuples_nullary (n : ℕ) :
    Fintype.card {f : Fin 0 → Fin n // Monotone f} = 1 := by
  let f : Fin 0 → Fin n := fun i => Fin.elim0 i
  have hf : Monotone f := by intro i; exact Fin.elim0 i
  have : Unique {g : Fin 0 → Fin n // Monotone g} :=
    ⟨⟨f,hf⟩, fun g => Subsingleton.elim _ _⟩
  exact Fintype.card_unique
end PiTensorProduct

namespace PiTensorProduct
section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin 0 => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin 0 => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin 0 => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin 0 => H)) := productNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- The exact multiplicity-normalized nullary family is orthonormal and spans the symmetric unit. -/
theorem orthonormal_span_symmetric_family_nullary (n : ℕ) (b : Fin n → H) :
    let m := fun f : {f : Fin 0 → Fin n // Monotone f} =>
      ∏ a : Fin n, Nat.factorial (Fintype.card {i : Fin 0 // f.1 i = a})
    let w := fun f : {f : Fin 0 → Fin n // Monotone f} =>
      (((Real.sqrt (m f : ℝ))⁻¹ : ℝ) : ℂ) •
        normalizedSymmetricTensor (Fin 0) H (fun i => b (f.1 i))
    Orthonormal ℂ w ∧ Submodule.span ℂ (Set.range w) =
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin 0) H)) := by
  intro m w
  let u : Fin 0 → H := fun i => Fin.elim0 i
  have hw (f : {f : Fin 0 → Fin n // Monotone f}) : w f = tprod ℂ u := by
    have hm : m f = 1 := by simp [m]
    simp only [w, hm, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
      one_smul, normalizedSymmetricTensor_nullary]
    congr 1
    funext i
    exact Fin.elim0 i
  have hn : ‖tprod ℂ u‖ = 1 := by
    have h := (isEmptyIsometry (M := fun _ : Fin 0 => H)).norm_map (tprod ℂ u)
    change ‖isEmptyEquiv (Fin 0) (tprod ℂ u)‖ = ‖tprod ℂ u‖ at h
    rw [isEmptyEquiv_apply_tprod, norm_one] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · constructor
    · intro f
      rw [hw]
      exact hn
    · intro f g hfg
      exact (hfg (Subsingleton.elim f g)).elim
  · rw [span_normalizedSymmetricTensor_nullary]
    apply top_unique
    intro x _
    let f : {f : Fin 0 → Fin n // Monotone f} :=
      ⟨fun i => Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
    have hx : x = (isEmptyEquiv (Fin 0) x) • w f := by
      rw [hw, ← NumStability.nullary_scalar_tensor]
      exact ((isEmptyEquiv (Fin 0)).symm_apply_apply x).symm
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self f))
end Hilbert
end PiTensorProduct

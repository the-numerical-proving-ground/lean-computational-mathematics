/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorSpan
import Mathlib.Tactic.FieldSimp

/-!
# Prescribed symmetry operators on the tensor quotient

Lifting the normalized alternating and symmetric multilinear maps with one
further inverse-square-root-factorial factor constructs the two actual
endomorphisms. Their elementary actions are the signed and unsigned
permutation averages. The tensor universal property gives unique linear
extensions, and the permutation laws give idempotence and exact full ranges.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable (ι H : Type*) [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Module ℂ H]

/-- The actual alternating permutation average on the full tensor quotient. -/
def tensorAntisymmetrizer : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ]
    PiTensorProduct ℂ (fun _ : ι => H) :=
  lift (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
    (normalizedAlternatingTensor ι H).toMultilinearMap)

/-- The actual unsigned permutation average on the full tensor quotient. -/
def tensorSymmetrizer : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ]
    PiTensorProduct ℂ (fun _ : ι => H) :=
  lift (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
    normalizedSymmetricTensor ι H)

variable {ι H}
/-- The two normalization factors multiply to the inverse factorial. -/
theorem factorialNormalization_mul_self (n : ℕ) :
    ((((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℝ) : ℂ)) = (Nat.factorial n : ℂ)⁻¹ := by
  have hs : ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) ^ 2 = (Nat.factorial n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ Nat.factorial n by positivity)
  rw [Complex.ofReal_inv, ← mul_inv, ← pow_two, hs]

/-- The exact normalization cancels the number of permutations, including the empty index. -/
theorem factorialNormalization_mul_self_mul (n : ℕ) :
    ((((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℝ) : ℂ)) * (Nat.factorial n : ℂ) = 1 := by
  rw [factorialNormalization_mul_self]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n)

@[simp] theorem tensorAntisymmetrizer_tprod (x : ι → H) :
    tensorAntisymmetrizer ι H (tprod ℂ x) =
      ((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
        normalizedAlternatingTensor ι H x := by
  simp [tensorAntisymmetrizer]

@[simp] theorem tensorSymmetrizer_tprod (x : ι → H) :
    tensorSymmetrizer ι H (tprod ℂ x) =
      ((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
        normalizedSymmetricTensor ι H x := by
  simp [tensorSymmetrizer]

/-- The prescribed alternating map is fixed by its actual tensor operator. -/
theorem tensorAntisymmetrizer_normalized (x : ι → H) :
    tensorAntisymmetrizer ι H (normalizedAlternatingTensor ι H x) =
      normalizedAlternatingTensor ι H x := by
  classical
  conv_lhs => rw [normalizedAlternatingTensor_apply, map_smul, map_sum]
  simp_rw [map_smul, tensorAntisymmetrizer_tprod]
  have hperm (σ : Equiv.Perm ι) : normalizedAlternatingTensor ι H (fun i => x (σ i)) =
      (Equiv.Perm.sign σ) • normalizedAlternatingTensor ι H x :=
    (normalizedAlternatingTensor ι H).map_perm x σ
  simp_rw [hperm]
  have hsign (σ : Equiv.Perm ι) (z : PiTensorProduct ℂ (fun _ : ι => H)) :
      (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
        (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
          (Equiv.Perm.sign σ) • z) =
      ((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) • z := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
  simp_rw [hsign]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, smul_smul]
  rw [mul_right_comm, factorialNormalization_mul_self_mul, one_smul]

/-- The prescribed symmetric map is fixed by its actual tensor operator. -/
theorem tensorSymmetrizer_normalized (x : ι → H) :
    tensorSymmetrizer ι H (normalizedSymmetricTensor ι H x) =
      normalizedSymmetricTensor ι H x := by
  conv_lhs => rw [normalizedSymmetricTensor_apply, map_smul, map_sum]
  simp_rw [tensorSymmetrizer_tprod,
    show ∀ σ : Equiv.Perm ι, normalizedSymmetricTensor ι H (fun i => x (σ i)) =
      normalizedSymmetricTensor ι H x from fun σ => normalizedSymmetricTensor_comp_perm x σ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, smul_smul]
  rw [mul_right_comm, factorialNormalization_mul_self_mul, one_smul]

/-- The actual alternating extension is idempotent on every tensor. -/
theorem tensorAntisymmetrizer_idempotent :
    (tensorAntisymmetrizer ι H).comp (tensorAntisymmetrizer ι H) = tensorAntisymmetrizer ι H := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorAntisymmetrizer_tprod, map_smul, tensorAntisymmetrizer_normalized]

/-- The actual symmetric extension is idempotent on every tensor. -/
theorem tensorSymmetrizer_idempotent :
    (tensorSymmetrizer ι H).comp (tensorSymmetrizer ι H) = tensorSymmetrizer ι H := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorSymmetrizer_tprod, map_smul, tensorSymmetrizer_normalized]

/-- The actual alternating operator is exactly the inverse-factorial signed average on pure tensors. -/
theorem tensorAntisymmetrizer_tprod_average (x : ι → H) :
    tensorAntisymmetrizer ι H (tprod ℂ x) =
      (Nat.factorial (Fintype.card ι) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          tprod ℂ (fun i => x (σ i))) := by
  rw [tensorAntisymmetrizer_tprod, normalizedAlternatingTensor_apply,
    smul_smul, factorialNormalization_mul_self]

/-- The actual symmetric operator is exactly the inverse-factorial unsigned average on pure tensors. -/
theorem tensorSymmetrizer_tprod_average (x : ι → H) :
    tensorSymmetrizer ι H (tprod ℂ x) =
      (Nat.factorial (Fintype.card ι) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm ι, tprod ℂ (fun i => x (σ i)) := by
  rw [tensorSymmetrizer_tprod, normalizedSymmetricTensor_apply,
    smul_smul, factorialNormalization_mul_self]

/-- The alternating elementary prescription has exactly one total linear extension. -/
theorem tensorAntisymmetrizer_existsUnique :
    ∃! P : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H),
      ∀ x : ι → H, P (tprod ℂ x) =
        ((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
          normalizedAlternatingTensor ι H x := by
  refine ⟨tensorAntisymmetrizer ι H, tensorAntisymmetrizer_tprod, ?_⟩
  intro Q hQ
  apply PiTensorProduct.ext
  ext x
  exact (hQ x).trans (tensorAntisymmetrizer_tprod x).symm

/-- The symmetric elementary prescription has exactly one total linear extension. -/
theorem tensorSymmetrizer_existsUnique :
    ∃! P : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H),
      ∀ x : ι → H, P (tprod ℂ x) =
        ((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
          normalizedSymmetricTensor ι H x := by
  refine ⟨tensorSymmetrizer ι H, tensorSymmetrizer_tprod, ?_⟩
  intro Q hQ
  apply PiTensorProduct.ext
  ext x
  exact (hQ x).trans (tensorSymmetrizer_tprod x).symm

/-- The alternating operator has precisely the full arbitrary-vector exterior span as its range. -/
theorem range_tensorAntisymmetrizer :
    LinearMap.range (tensorAntisymmetrizer ι H) =
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)) := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, tensorAntisymmetrizer_tprod]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self x)))
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨normalizedAlternatingTensor ι H x, tensorAntisymmetrizer_normalized x⟩

/-- The symmetric operator has precisely the full arbitrary-vector symmetric span as its range. -/
theorem range_tensorSymmetrizer :
    LinearMap.range (tensorSymmetrizer ι H) =
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)) := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, tensorSymmetrizer_tprod]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self x)))
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨normalizedSymmetricTensor ι H x, tensorSymmetrizer_normalized x⟩

end PiTensorProduct

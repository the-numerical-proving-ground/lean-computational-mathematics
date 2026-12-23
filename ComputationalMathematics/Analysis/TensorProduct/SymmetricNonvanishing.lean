/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorSpan
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharZero.Infinite

/-!
# Nonvanishing of normalized symmetric tensor products

A finite family of nonzero vectors over an infinite field admits one dual functional that is nonzero on every member. Contracting the actual complex tensor quotient by the product of that functional evaluates its normalized symmetric product to the inverse-square-root-factorial coefficient times the factorial and all functional values. This scalar is nonzero, with no independence or distinctness assumption on the factors.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Module.Dual
/-- A finite family of nonzero vectors over an infinite field has one common nonvanishing dual. -/
theorem exists_forall_apply_ne_zero {ι K V : Type*} [Finite ι] [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (x : ι → V) (hx : ∀ i, x i ≠ 0) :
    ∃ φ : Module.Dual K V, ∀ i, φ (x i) ≠ 0 := by
  let f : ι → Module.Dual K (Module.Dual K V) := fun i => Module.Dual.eval K V (x i)
  exact exists_forall_ne_zero_of_forall_exists f (fun i =>
    Module.Projective.exists_dual_ne_zero K (hx i))
end Module.Dual

namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Module ℂ H]

/-- The actual tensor contraction by a fixed factor functional in every slot. -/
def scalarContraction (φ : H →ₗ[ℂ] ℂ) : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] ℂ :=
  lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap (fun _ => φ))

omit [DecidableEq ι] in
/-- The contraction of an elementary tensor is the product of the actual functional values. -/
@[simp] theorem scalarContraction_tprod (φ : H →ₗ[ℂ] ℂ) (x : ι → H) :
    scalarContraction φ (tprod ℂ x) = ∏ i, φ (x i) := by
  rw [scalarContraction, lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

/-- Every permutation has the same scalar contraction, retaining the prescribed normalization. -/
theorem scalarContraction_normalizedSymmetricTensor (φ : H →ₗ[ℂ] ℂ) (x : ι → H) :
    scalarContraction φ (normalizedSymmetricTensor ι H x) =
      (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) *
        (Nat.factorial (Fintype.card ι) : ℂ)) * ∏ i, φ (x i) := by
  rw [normalizedSymmetricTensor_apply, map_smul, map_sum]
  simp only [scalarContraction_tprod, smul_eq_mul]
  have hprod (σ : Equiv.Perm ι) : (∏ i, φ (x (σ i))) = ∏ i, φ (x i) :=
    Equiv.prod_comp σ (fun i => φ (x i))
  simp_rw [hprod]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

/-- Nonzero factors have a nonzero actual normalized symmetric product, even when dependent. -/
theorem normalizedSymmetricTensor_ne_zero (x : ι → H) (hx : ∀ i, x i ≠ 0) :
    normalizedSymmetricTensor ι H x ≠ 0 := by
  obtain ⟨φ,hφ⟩ := Module.Dual.exists_forall_apply_ne_zero (K := ℂ) x hx
  have hp : (0 : ℝ) < Nat.factorial (Fintype.card ι) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  have hc : (((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr hp)
  have hf : (Nat.factorial (Fintype.card ι) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card ι)
  have hprod : (∏ i, φ (x i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hφ i)
  have hcontract : scalarContraction φ (normalizedSymmetricTensor ι H x) ≠ 0 := by
    rw [scalarContraction_normalizedSymmetricTensor]
    exact mul_ne_zero (mul_ne_zero hc hf) hprod
  intro hzero
  exact hcontract (by rw [hzero,map_zero])

end PiTensorProduct

/-
SPDX-License-Identifier: MIT
-/
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic

/-!
# The span of normalized alternating tensors

The normalized alternating tensor is the signed permutation sum with coefficient
`1 / sqrt(k!)` in the actual indexed tensor quotient. Its full arbitrary-vector
span equals the span of the strictly increasing wedges of any ordered basis.
The proof uses the existing alternating-map basis extensionality and sorting;
it assumes neither an exterior basis nor a dimension formula.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct

/-- The actual normalized alternating tensor map, including its scalar unit at arity zero. -/
def normalizedAlternatingTensor (ι H : Type*) [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module ℂ H] :
    AlternatingMap ℂ H (PiTensorProduct ℂ (fun _ : ι => H)) ι :=
  (((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ) •
    MultilinearMap.alternatization (tprod ℂ)

/-- No normalization beyond the inverse square root of the factorial occurs. -/
theorem normalizedAlternatingTensor_apply {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module ℂ H] (x : ι → H) :
    normalizedAlternatingTensor ι H x =
      (((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          tprod ℂ (fun i => x (σ i))) := by
  rw [normalizedAlternatingTensor, smul_apply,
    MultilinearMap.alternatization_apply]
  congr 1

/-- Sorted distinct basis wedges span exactly all arbitrary normalized alternating tensors. -/
theorem span_normalizedAlternatingTensor_eq_span_strictMono_basis
    {k : ℕ} {α H : Type*} [LinearOrder α] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis α ℂ H) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H)) =
      Submodule.span ℂ (Set.range (fun f : {f : Fin k → α // StrictMono f} =>
        normalizedAlternatingTensor (Fin k) H (fun i => b (f.1 i)))) := by
  classical
  let F := normalizedAlternatingTensor (Fin k) H
  let S := Submodule.span ℂ (Set.range (fun f : {f : Fin k → α // StrictMono f} =>
    F (fun i => b (f.1 i))))
  have hm (v : Fin k → α) (hv : Function.Injective v) : F (fun i => b (v i)) ∈ S := by
    let σ := Tuple.sort v
    let f : {f : Fin k → α // StrictMono f} :=
      ⟨v ∘ σ, (Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)⟩
    have h : F ((fun i => b (v i)) ∘ σ) ∈ S :=
      Submodule.subset_span (Set.mem_range_self f)
    rw [F.map_perm] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using h
    · have hneg : -F (fun i => b (v i)) ∈ S := by simpa [hs, Units.smul_def] using h
      simpa using S.neg_mem hneg
  have hz : S.mkQ.compAlternatingMap F = 0 := by
    apply b.ext_alternating
    intro v hv
    change S.mkQ (F (fun i => b (v i))) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hm v hv)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have h := DFunLike.congr_fun hz x
    change S.mkQ (F x) = 0 at h
    exact (Submodule.Quotient.mk_eq_zero S).mp h
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (fun i => b (f.1 i)))
end PiTensorProduct

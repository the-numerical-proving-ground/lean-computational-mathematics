/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.IntrinsicTupleVolume
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Single-side shears of real vector tuples

A side shear adds an arbitrary real linear combination of the other current sides to one chosen side. It preserves their actual span and every alternating coordinate determinant, hence the real Gram determinant and the independently measured intrinsic geometric volume. Finite successive shears act on the tuple produced by the preceding operation.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

/-- Update exactly one side, ignoring its own coefficient. -/
def sideShear (x : Fin k → H) (i : Fin k) (c : Fin k → ℝ) : Fin k → H :=
  Function.update x i (x i + ∑ j ∈ Finset.univ.erase i, c j • x j)

/-- Apply a list of single-side operations in the order given. Supplying the
operation explicitly preserves its public name when the fold is unfolded. -/
def foldSideOperations {α : Type*} {m : ℕ}
    (step : (Fin m → α) → Fin m → (Fin m → ℝ) → Fin m → α)
    (ops : List (Fin m × (Fin m → ℝ))) (x : Fin m → α) : Fin m → α :=
  ops.foldl (fun y op => step y op.1 op.2) x

/-- Every operation in the list acts on the current tuple. -/
def applyShears (ops : List (Fin k × (Fin k → ℝ))) (x : Fin k → H) : Fin k → H :=
  delta% foldSideOperations sideShear ops x

/-- The actual span is invariant under every other-side linear-combination shear. -/
theorem span_sideShear (x : Fin k → H) (i : Fin k) (c : Fin k → ℝ) :
    Submodule.span ℝ (Set.range (sideShear x i c)) = Submodule.span ℝ (Set.range x) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · subst j
      simp only [sideShear,Function.update_self]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j))))
    · simpa only [sideShear,Function.update_of_ne hj] using
        (Submodule.subset_span (Set.mem_range_self j) : x j ∈ Submodule.span ℝ (Set.range x))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · subst j
      have hs : ∑ j ∈ Finset.univ.erase i, c j • x j ∈
          Submodule.span ℝ (Set.range (sideShear x i c)) := by
        apply Submodule.sum_mem
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hm := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := sideShear x i c) j)
        rw [sideShear,Function.update_of_ne hji] at hm
        exact Submodule.smul_mem _ _ hm
      have hm := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := sideShear x i c) i)
      rw [sideShear,Function.update_self] at hm
      simpa only [add_sub_cancel_right] using! Submodule.sub_mem _ hm hs
    · have hm := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := sideShear x i c) j)
      simpa only [sideShear,Function.update_of_ne hj] using hm

/-- Any alternating determinant ignores addition of other-slot linear combinations. -/
theorem alternatingMap_sideShear (ω : H [⋀^Fin k]→ₗ[ℝ] ℝ)
    (x : Fin k → H) (i : Fin k) (c : Fin k → ℝ) : ω (sideShear x i c) = ω x := by
  classical
  rw [sideShear,ω.map_update_add,ω.map_update_sum,Function.update_eq_self]
  have hz : (∑ j ∈ Finset.univ.erase i, ω (Function.update x i (c j • x j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [ω.map_update_smul,ω.map_update_self x (Finset.mem_erase.mp hj).1.symm,smul_zero]
  rw [hz,add_zero]

variable [FiniteDimensional ℝ H]

/-- Gram determinants are invariant under every actual single-side shear. -/
theorem det_real_gram_sideShear (x : Fin k → H) (i : Fin k) (c : Fin k → ℝ) :
    Matrix.det (Matrix.gram ℝ (sideShear x i c)) = Matrix.det (Matrix.gram ℝ x) := by
  classical
  by_cases h : Module.finrank ℝ (tupleSpan x) = k
  · let q := (stdOrthonormalBasis ℝ (tupleSpan x)).reindex (finCongr h)
    have hv (j) : (sideShear (H := tupleSpan x) (tupleInSpan x) i c j : H) = sideShear x i c j := by
      by_cases hj : j = i
      · subst j
        simp [sideShear,tupleInSpan]
      · simp [sideShear,Function.update_of_ne hj,tupleInSpan]
    have hGram : Matrix.gram ℝ (sideShear (H := tupleSpan x) (tupleInSpan x) i c) =
        Matrix.gram ℝ (sideShear x i c) := by
      ext a b
      change inner ℝ (sideShear (H := tupleSpan x) (tupleInSpan x) i c a : H)
        (sideShear (H := tupleSpan x) (tupleInSpan x) i c b : H) = _
      rw [hv,hv]
      rfl
    rw [←hGram,det_real_gram_eq_basis_det_sq q,alternatingMap_sideShear]
    exact (det_real_gram_eq_basis_det_sq q (tupleInSpan x)).symm
  · have hs : tupleSpan (sideShear x i c) = tupleSpan x := span_sideShear x i c
    rw [det_real_gram_eq_zero_of_rank_ne x h,
      det_real_gram_eq_zero_of_rank_ne _ (by rwa [hs])]

/-- The independently defined geometric volume itself is invariant, without squaring or realness premises. -/
theorem intrinsicTupleVolume_sideShear (x : Fin k → H) (i : Fin k) (c : Fin k → ℝ) :
    intrinsicTupleVolume (sideShear x i c) = intrinsicTupleVolume x := by
  apply (sq_eq_sq₀ (intrinsicTupleVolume_nonneg _) (intrinsicTupleVolume_nonneg _)).mp
  rw [←det_real_gram_eq_intrinsicTupleVolume_sq,←det_real_gram_eq_intrinsicTupleVolume_sq,
    det_real_gram_sideShear]

end NumStability

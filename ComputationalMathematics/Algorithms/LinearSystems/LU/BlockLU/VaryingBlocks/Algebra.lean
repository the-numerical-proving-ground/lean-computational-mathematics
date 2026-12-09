import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.VaryingBlocks.Basic

/-!
# Algebra for unequal-block LU

Reindexing and block-multiplication identities used by the unequal-order
factorization API.
-/

namespace NumStability

open scoped BigOperators Matrix

noncomputable section

/-- The reindexed block constructor preserves multiplication. -/
theorem VaryingFromBlocks_mul {r n : ℕ}
    (A11 : Matrix (Fin r) (Fin r) ℝ)
    (A12 : Matrix (Fin r) (Fin n) ℝ)
    (A21 : Matrix (Fin n) (Fin r) ℝ)
    (A22 : Matrix (Fin n) (Fin n) ℝ)
    (B11 : Matrix (Fin r) (Fin r) ℝ)
    (B12 : Matrix (Fin r) (Fin n) ℝ)
    (B21 : Matrix (Fin n) (Fin r) ℝ)
    (B22 : Matrix (Fin n) (Fin n) ℝ) :
    VaryingFromBlocks A11 A12 A21 A22 *
        VaryingFromBlocks B11 B12 B21 B22 =
      VaryingFromBlocks
        (A11 * B11 + A12 * B21) (A11 * B12 + A12 * B22)
        (A21 * B11 + A22 * B21) (A21 * B12 + A22 * B22) := by
  apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
  change VaryingToBlocks
      (VaryingFromBlocks A11 A12 A21 A22 *
        VaryingFromBlocks B11 B12 B21 B22) =
    VaryingToBlocks
      (VaryingFromBlocks
        (A11 * B11 + A12 * B21) (A11 * B12 + A12 * B22)
        (A21 * B11 + A22 * B21) (A21 * B12 + A22 * B22))
  rw [show VaryingToBlocks
      (VaryingFromBlocks A11 A12 A21 A22 *
        VaryingFromBlocks B11 B12 B21 B22) =
      VaryingToBlocks
          (VaryingFromBlocks A11 A12 A21 A22) *
        VaryingToBlocks
          (VaryingFromBlocks B11 B12 B21 B22) by
    simp [VaryingToBlocks]]
  simp [Matrix.fromBlocks_multiply]

/-- Recovering the first/tail split commutes with ordinary matrix
multiplication. -/
theorem VaryingToBlocks_mul {r n : ℕ}
    (A B : Matrix (Fin (r + n)) (Fin (r + n)) ℝ) :
    VaryingToBlocks (A * B) =
      VaryingToBlocks A * VaryingToBlocks B := by
  simp [VaryingToBlocks]

/-- The four ordinary block equations extracted from an exact product. -/
theorem VaryingProductBlocks {r n : ℕ}
    {A L U : Matrix (Fin (r + n)) (Fin (r + n)) ℝ}
    (hprod : L * U = A) :
    let Lb := VaryingToBlocks L
    let Ub := VaryingToBlocks U
    let Ab := VaryingToBlocks A
    Lb.toBlocks₁₁ * Ub.toBlocks₁₁ +
          Lb.toBlocks₁₂ * Ub.toBlocks₂₁ = Ab.toBlocks₁₁ ∧
      Lb.toBlocks₁₁ * Ub.toBlocks₁₂ +
          Lb.toBlocks₁₂ * Ub.toBlocks₂₂ = Ab.toBlocks₁₂ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₁ +
          Lb.toBlocks₂₂ * Ub.toBlocks₂₁ = Ab.toBlocks₂₁ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₂ +
          Lb.toBlocks₂₂ * Ub.toBlocks₂₂ = Ab.toBlocks₂₂ := by
  dsimp only
  have hblocks :
      VaryingToBlocks L * VaryingToBlocks U =
        VaryingToBlocks A := by
    rw [← VaryingToBlocks_mul, hprod]
  rw [← Matrix.fromBlocks_toBlocks (VaryingToBlocks L),
    ← Matrix.fromBlocks_toBlocks (VaryingToBlocks U),
    Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_toBlocks (VaryingToBlocks A)] at hblocks
  constructor
  · exact congrArg Matrix.toBlocks₁₁ hblocks
  constructor
  · exact congrArg Matrix.toBlocks₁₂ hblocks
  constructor
  · exact congrArg Matrix.toBlocks₂₁ hblocks
  · exact congrArg Matrix.toBlocks₂₂ hblocks

@[simp] theorem VaryingBlockUnitLower_fromBlocks {r : ℕ}
    {rs : List ℕ}
    (L21 : Matrix (Fin rs.sum) (Fin r) ℝ)
    (L22 : Matrix (Fin rs.sum) (Fin rs.sum) ℝ) :
    VaryingBlockUnitLower (r :: rs)
        (VaryingFromBlocks 1 0 L21 L22) ↔
      VaryingBlockUnitLower rs L22 := by
  simp [VaryingBlockUnitLower]

@[simp] theorem VaryingBlockUpper_fromBlocks {r : ℕ}
    {rs : List ℕ}
    (U11 : Matrix (Fin r) (Fin r) ℝ)
    (U12 : Matrix (Fin r) (Fin rs.sum) ℝ)
    (U22 : Matrix (Fin rs.sum) (Fin rs.sum) ℝ) :
    VaryingBlockUpper (r :: rs)
        (VaryingFromBlocks U11 U12 0 U22) ↔
      VaryingBlockUpper rs U22 := by
  simp [VaryingBlockUpper]

/-- Updating only rows in the first scalar block row preserves the recursive
block-upper shape. -/
theorem VaryingBlockUpper_sub_mul_of_rows_zero {s r : ℕ}
    {ss : List ℕ}
    {U : Matrix
      (Fin (List.foldr (fun r n => r + n) 0 (s :: ss)))
      (Fin (List.foldr (fun r n => r + n) 0 (s :: ss))) ℝ}
    (hU : VaryingBlockUpper (s :: ss) U)
    (X : Matrix
      (Fin (List.foldr (fun r n => r + n) 0 (s :: ss))) (Fin r) ℝ)
    (B : Matrix (Fin r)
      (Fin (List.foldr (fun r n => r + n) 0 (s :: ss))) ℝ)
    (hXzero : ∀ i : Fin (List.foldr (fun r n => r + n) 0 (s :: ss)),
      s ≤ i.val → ∀ j : Fin r, X i j = 0) :
    VaryingBlockUpper (s :: ss) (U - X * B) := by
  have hshape : (VaryingToBlocks U).toBlocks₂₁ = 0 ∧
      VaryingBlockUpper ss
        (VaryingToBlocks U).toBlocks₂₂ := by
    simpa only [VaryingBlockUpper] using hU
  refine ⟨?_, ?_⟩
  · ext i j
    have hu := congr_fun (congr_fun hshape.1 i) j
    change U (Fin.natAdd s i)
      (Fin.castAdd (List.foldr (fun r n => r + n) 0 ss) j) = 0 at hu
    change U (Fin.natAdd s i)
        (Fin.castAdd (List.foldr (fun r n => r + n) 0 ss) j) -
      (X * B) (Fin.natAdd s i)
        (Fin.castAdd (List.foldr (fun r n => r + n) 0 ss) j) = 0
    have hx : ∀ q : Fin r, X (Fin.natAdd s i) q = 0 :=
      hXzero (Fin.natAdd s i) (by simp)
    rw [show (X * B) (Fin.natAdd s i)
        (Fin.castAdd (List.foldr (fun r n => r + n) 0 ss) j) = 0 by
      change (∑ q : Fin r, X (Fin.natAdd s i) q *
        B q (Fin.castAdd (List.foldr (fun r n => r + n) 0 ss) j)) = 0
      apply Finset.sum_eq_zero
      intro q _hq
      rw [hx q, zero_mul]]
    exact sub_eq_zero.mpr hu
  · have heq : (VaryingToBlocks (U - X * B)).toBlocks₂₂ =
        (VaryingToBlocks U).toBlocks₂₂ := by
      ext i j
      change U (Fin.natAdd s i) (Fin.natAdd s j) -
          (X * B) (Fin.natAdd s i) (Fin.natAdd s j) =
        U (Fin.natAdd s i) (Fin.natAdd s j)
      have hx : ∀ q : Fin r, X (Fin.natAdd s i) q = 0 :=
        hXzero (Fin.natAdd s i) (by simp)
      rw [show (X * B) (Fin.natAdd s i) (Fin.natAdd s j) = 0 by
        change (∑ q : Fin r, X (Fin.natAdd s i) q *
          B q (Fin.natAdd s j)) = 0
        apply Finset.sum_eq_zero
        intro q _hq
        rw [hx q, zero_mul]]
      exact sub_zero _
    rw [heq]
    exact hshape.2

/-- Splitting a cumulative leading prefix exposes the original first block
and the corresponding leading part of the tail. -/
theorem VaryingLeadingSubmatrix_cons_succ {r : ℕ}
    (rs : List ℕ)
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ) (k : ℕ) :
    VaryingLeadingSubmatrix (r :: rs) A (k + 1) =
      VaryingFromBlocks
        (VaryingToBlocks A).toBlocks₁₁
        ((VaryingToBlocks A).toBlocks₁₂.submatrix
          id (Fin.castLE (sum_take_le_sum rs k)))
        ((VaryingToBlocks A).toBlocks₂₁.submatrix
          (Fin.castLE (sum_take_le_sum rs k)) id)
        (VaryingLeadingSubmatrix rs
          (VaryingToBlocks A).toBlocks₂₂ k) := by
  let P : Matrix (Fin (r + (rs.take k).sum))
      (Fin (r + (rs.take k).sum)) ℝ :=
    A.submatrix
      (Fin.castLE (Nat.add_le_add_left (sum_take_le_sum rs k) r))
      (Fin.castLE (Nat.add_le_add_left (sum_take_le_sum rs k) r))
  have hP : VaryingLeadingSubmatrix (r :: rs) A (k + 1) = P := by
    ext i j
    simp [VaryingLeadingSubmatrix, P, Matrix.submatrix_apply]
  rw [hP]
  apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
  change VaryingToBlocks P =
    VaryingToBlocks
      (VaryingFromBlocks
        (VaryingToBlocks A).toBlocks₁₁
        ((VaryingToBlocks A).toBlocks₁₂.submatrix
          id (Fin.castLE (sum_take_le_sum rs k)))
        ((VaryingToBlocks A).toBlocks₂₁.submatrix
          (Fin.castLE (sum_take_le_sum rs k)) id)
        (VaryingLeadingSubmatrix rs
          (VaryingToBlocks A).toBlocks₂₂ k))
  rw [VaryingToBlocks_fromBlocks]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [P, VaryingLeadingSubmatrix, VaryingToBlocks,
      Matrix.submatrix_apply, Matrix.fromBlocks] <;>
    apply congrArg₂ A <;> apply Fin.ext <;> simp

/-- The first cumulative leading submatrix is exactly the leading diagonal
block. -/
theorem VaryingLeadingSubmatrix_cons_one {r : ℕ}
    (rs : List ℕ)
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ) :
    VaryingLeadingSubmatrix (r :: rs) A 1 =
      (VaryingToBlocks A).toBlocks₁₁ := by
  ext i j
  simp [VaryingLeadingSubmatrix, VaryingToBlocks,
    Matrix.submatrix_apply]
  apply congrArg₂ A <;> apply Fin.ext <;> simp


end

end NumStability

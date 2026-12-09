import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# Pivoting GaussJordanPivoting

Canonical destination for material split out of
`NumStability.Algorithms.GaussJordanPivoting` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Finset BigOperators

namespace NumStability

namespace MatrixInverseAnalysis

/-- Candidate rows for the step-`k` pivot search: all row indices `i ≥ k`
-/
def pivotCandidates (n : ℕ) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k ≤ i)

@[simp] lemma mem_pivotCandidates {k i : Fin n} :
    i ∈ pivotCandidates n k ↔ k ≤ i := by
  simp [pivotCandidates]

lemma pivotCandidates_nonempty (k : Fin n) :
    (pivotCandidates n k).Nonempty :=
  ⟨k, by simp⟩

/-- **Partial-pivot row selection** ("Find `r` such that
    `|a_rk| = max_{i≥k} |a_ik|`").  Realized by choosing an argmax of the
    magnitude `|A i k|` over the candidate rows `i ≥ k`. -/
noncomputable def matrixInversePivotRow (A : Fin n → Fin n → ℝ) (k : Fin n) : Fin n :=
  (Finset.exists_max_image (pivotCandidates n k) (fun i => |A i k|)
    (pivotCandidates_nonempty k)).choose

lemma pivotRow_mem (A : Fin n → Fin n → ℝ) (k : Fin n) :
    matrixInversePivotRow A k ∈ pivotCandidates n k :=
  (Finset.exists_max_image (pivotCandidates n k) (fun i => |A i k|)
    (pivotCandidates_nonempty k)).choose_spec.1

/-- The selected pivot row is `≥ k` (interchange never reaches above the
    diagonal). -/
lemma pivotRow_ge (A : Fin n → Fin n → ℝ) (k : Fin n) :
    k ≤ matrixInversePivotRow A k := by
  have := pivotRow_mem A k
  simpa using this

/-- The selected pivot attains the column maximum over rows `i ≥ k`. -/
lemma pivotRow_max (A : Fin n → Fin n → ℝ) (k : Fin n) :
    ∀ i : Fin n, k ≤ i → |A i k| ≤ |A (matrixInversePivotRow A k) k| := by
  intro i hi
  have hspec := (Finset.exists_max_image (pivotCandidates n k)
    (fun i => |A i k|) (pivotCandidates_nonempty k)).choose_spec.2
  exact hspec i (by simpa using hi)

/-- The step-`k` row interchange of ("Swap rows `k` and `r`"),
    modeled as the transposition `Equiv.swap k r`.  Because it is an `Equiv`,
    the accumulated product of such swaps is automatically a *genuine*
    permutation. -/
def matrixInverseSwap (k r : Fin n) : Equiv.Perm (Fin n) := Equiv.swap k r

/-- Apply a row permutation `σ` to a matrix: `(σ · A) i j = A (σ i) j`. -/
def permRows (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => A (σ i) j

/-- **The interchange state is a genuine permutation.**  Every `Equiv.Perm`
     is
    bijective, i.e. satisfies the repo's `IsPermutation` predicate. -/
lemma perm_isPermutation (σ : Equiv.Perm (Fin n)) :
    NumStability.IsPermutation n σ := σ.bijective

/-- A swap keeps the "≥ k" range invariant: if `k ≤ r` and `k ≤ i`, then the
    swapped index `swap k r i` is still `≥ k`. -/
lemma swap_ge {k r i : Fin n} (hkr : k ≤ r) (hi : k ≤ i) :
    k ≤ Equiv.swap k r i := by
  rcases eq_or_ne i k with rfl | hik
  · simpa [Equiv.swap_apply_left] using hkr
  rcases eq_or_ne i r with rfl | hir
  · simp [Equiv.swap_apply_right]
  · simpa [Equiv.swap_apply_of_ne_of_ne hik hir] using hi

/-- Swapping the pivot row `r = pivotRow A k` into position `k` makes the
    `(k,k)` entry the maximum-magnitude entry of column `k` over all rows
    `i ≥ k`.  This is the property that underlies the partial-pivoting
    multiplier bound. -/
lemma pivoted_colmax (A : Fin n → Fin n → ℝ) (k : Fin n) :
    ∀ i : Fin n, k ≤ i →
      |permRows (matrixInverseSwap k (matrixInversePivotRow A k)) A i k| ≤
      |permRows (matrixInverseSwap k (matrixInversePivotRow A k)) A k k| := by
  intro i hi
  set r := matrixInversePivotRow A k with hr
  have hkr : k ≤ r := pivotRow_ge A k
  -- (σ · A) k k = A r k
  have hkk : permRows (matrixInverseSwap k r) A k k = A r k := by
    simp [permRows, matrixInverseSwap, Equiv.swap_apply_left]
  -- (σ · A) i k = A (swap k r i) k, and swap k r i ≥ k
  have hik : permRows (matrixInverseSwap k r) A i k = A (Equiv.swap k r i) k := rfl
  have hge : k ≤ Equiv.swap k r i := swap_ge hkr hi
  rw [hik, hkk]
  exact pivotRow_max A k (Equiv.swap k r i) hge

/-- Step-`k` elimination multiplier for row `i` (
    `m = A(row_ind, k) / A(k, k)`). -/
noncomputable def matrixInverseMultiplier (A : Fin n → Fin n → ℝ) (k i : Fin n) : ℝ :=
  A i k / A k k

/-- **Partial-pivoting multiplier bound.**  If the `(k,k)` entry is the
    column maximum over rows `i ≥ k` (as produced by the pivot swap) and is
    nonzero, then the elimination multiplier `m_i = A i k / A k k` has
    magnitude `≤ 1` for every row `i ≥ k`.  This is the sub-diagonal
    partial-pivoting bound `|m_ik| ≤ 1`. -/
lemma multiplier_abs_le_one
    (A : Fin n → Fin n → ℝ) (k i : Fin n)
    (hmax : |A i k| ≤ |A k k|) (hpiv : A k k ≠ 0) :
    |matrixInverseMultiplier A k i| ≤ 1 := by
  unfold matrixInverseMultiplier
  rw [abs_div]
  have hpos : 0 < |A k k| := abs_pos.mpr hpiv
  rw [div_le_one hpos]
  exact hmax

/-- The partial-pivoting multiplier bound, specialized to the matrix as it
    stands *after* the pivot swap of the algorithm: for every row `i ≥ k`,
    the multiplier has magnitude `≤ 1`, provided the pivot is nonzero
    (guaranteed here by nonsingularity of `A`). -/
lemma pivoted_multiplier_abs_le_one
    (A : Fin n → Fin n → ℝ) (k i : Fin n) (hi : k ≤ i)
    (hpiv : permRows (matrixInverseSwap k (matrixInversePivotRow A k)) A k k ≠ 0) :
    |matrixInverseMultiplier
        (permRows (matrixInverseSwap k (matrixInversePivotRow A k)) A) k i| ≤ 1 :=
  multiplier_abs_le_one _ k i (pivoted_colmax A k i hi) hpiv

/-- **Step-`k` GJE elimination update** (
    `A(row_ind, k:n) = A(row_ind, k:n) - m * A(k, k:n)`), applied to the WHOLE
    off-diagonal column (rows both above and below the pivot).  The pivot row
    `k` is left unchanged. -/
noncomputable def matrixInverseEliminate (A : Fin n → Fin n → ℝ) (k : Fin n) :
    Fin n → Fin n → ℝ :=
  fun i j =>
    if i = k then A i j
    else A i j - matrixInverseMultiplier A k i * A k j

/-- **Step-`k` GJE elementary matrix** `G_k`: the identity except that column
    `k` carries the negated multipliers `-m_i` in the off-diagonal rows.
    Left multiplication by `G_k` performs the elimination update. -/
noncomputable def elimMatrix (A : Fin n → Fin n → ℝ) (k : Fin n) :
    Fin n → Fin n → ℝ :=
  fun i j =>
    if i = j then 1
    else if j = k then -matrixInverseMultiplier A k i
    else 0

/-- The elimination update is exactly left multiplication by the elementary
    matrix `G_k`:  `eliminate A k = G_k · A`. -/
lemma eliminate_eq_matMul (A : Fin n → Fin n → ℝ) (k : Fin n) :
    matrixInverseEliminate A k = NumStability.matMul n (elimMatrix A k) A := by
  ext i j
  unfold matrixInverseEliminate NumStability.matMul
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    -- row i of G_i is the unit vector e_i
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        elimMatrix A i i x * A x j = (if i = x then A x j else 0) := by
      intro x _
      unfold elimMatrix
      by_cases hx : i = x
      · subst hx; simp
      · rw [ite_eq_right hx, ite_eq_right (by simpa [eq_comm] using hx), zero_mul, ite_eq_right hx]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
    simp
  · rw [ite_eq_right hik]
    -- row i of G_i has 1 at column i and -m_i at column k
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        elimMatrix A k i x * A x j =
          (if i = x then A x j else 0) +
            (if x = k then -matrixInverseMultiplier A k i * A x j else 0) := by
      intro x _
      unfold elimMatrix
      by_cases hx : i = x
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hik, one_mul, add_zero]
      · rw [ite_eq_right hx]
        by_cases hxk : x = k
        · subst hxk
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hx, zero_add]
        · rw [ite_eq_right hxk, ite_eq_right hx, ite_eq_right hxk, zero_mul, add_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp
    ring

/-- **Reduced form (column zeroing).**  After the step-`k` elimination, every
    off-diagonal entry of column `k` is zero — the defining action of
    Gauss–Jordan elimination.  Requires the pivot `A k k ≠ 0`. -/
lemma eliminate_column_zero
    (A : Fin n → Fin n → ℝ) (k : Fin n) (hpiv : A k k ≠ 0) :
    ∀ i : Fin n, i ≠ k → matrixInverseEliminate A k i k = 0 := by
  intro i hik
  unfold matrixInverseEliminate matrixInverseMultiplier
  rw [ite_eq_right hik, div_mul_cancel₀ _ hpiv, sub_self]

/-- The step-`k` elimination leaves the pivot row `k` unchanged. -/
lemma eliminate_pivot_row (A : Fin n → Fin n → ℝ) (k : Fin n) :
    ∀ j : Fin n, matrixInverseEliminate A k k j = A k j := by
  intro j; unfold matrixInverseEliminate; rw [ite_eq_left rfl]

/-- The step-`k` elimination does not touch any column `j` in which the pivot
    row already vanishes; in particular it preserves any earlier-zeroed
    off-diagonal column. -/
lemma eliminate_preserves_zero_column
    (A : Fin n → Fin n → ℝ) (k j : Fin n) (hj : A k j = 0) :
    ∀ i : Fin n, matrixInverseEliminate A k i j = A i j := by
  intro i
  unfold matrixInverseEliminate
  by_cases hik : i = k
  · rw [ite_eq_left hik]
  · rw [ite_eq_right hik, hj, mul_zero, sub_zero]

/-- One full pass of the loop body at column `k`: search the
    pivot, swap it into row `k`, then eliminate the whole off-diagonal
    column. -/
noncomputable def stepMat (A : Fin n → Fin n → ℝ) (k : Fin n) :
    Fin n → Fin n → ℝ :=
  matrixInverseEliminate (permRows (matrixInverseSwap k (matrixInversePivotRow A k)) A) k

/-- The elimination loop, run for the first `t` columns
    `0, 1, …, t-1` (interleaving pivot search, row swap and elimination at
    each column, exactly as in the statement). -/
noncomputable def matrixInverseReduce (A : Fin n → Fin n → ℝ) : ℕ → (Fin n → Fin n → ℝ)
  | 0 => A
  | (t + 1) =>
      if h : t < n then stepMat (matrixInverseReduce A t) ⟨t, h⟩
      else matrixInverseReduce A t

/-- `reducedUpTo t M`: the first `t` columns of `M` are already in
    reduced (diagonal) form — every off-diagonal entry of column `j` with
    `j < t` is zero. -/
def reducedUpTo (t : ℕ) (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ j : Fin n, j.val < t → ∀ i : Fin n, i ≠ j → M i j = 0

/-- A swap of `k, r` fixes any index `j ∉ {k, r}`, hence maps every `a ≠ j`
    away from `j` (bijectivity). -/
lemma swap_apply_ne {k r j a : Fin n}
    (hjk : j ≠ k) (hjr : j ≠ r) (ha : a ≠ j) :
    Equiv.swap k r a ≠ j := by
  intro h
  have hfix : Equiv.swap k r j = j := Equiv.swap_apply_of_ne_of_ne hjk hjr
  rw [← hfix] at h
  exact ha ((Equiv.swap k r).injective h)

/-- **Reduced-form invariant of the loop.**  Under the standard
    nonsingularity side condition that every pivot encountered is nonzero,
    after processing the first `t` columns the matrix `matrixInverseReduce A t`
    has its first `t` columns in diagonal form.  The pivot search + swap +
    whole-column elimination at each column zeroes the current column while
    preserving all previously reduced columns. -/
theorem reduce_ReducedUpTo (A : Fin n → Fin n → ℝ)
    (hpiv : ∀ s : ℕ, ∀ hs : s < n,
      permRows
          (matrixInverseSwap ⟨s, hs⟩ (matrixInversePivotRow (matrixInverseReduce A s) ⟨s, hs⟩))
          (matrixInverseReduce A s) ⟨s, hs⟩ ⟨s, hs⟩ ≠ 0) :
    ∀ t : ℕ, reducedUpTo t (matrixInverseReduce A t) := by
  intro t
  induction t with
  | zero => intro j hj; exact absurd hj (by omega)
  | succ t ih =>
      intro j hj i hij
      by_cases h : t < n
      · -- process column k = ⟨t, h⟩ on R = reduce A t
        set R := matrixInverseReduce A t with hR
        set k : Fin n := ⟨t, h⟩ with hk
        set r := matrixInversePivotRow R k with hrdef
        set P := permRows (matrixInverseSwap k r) R with hP
        have hstep : matrixInverseReduce A (t + 1) = matrixInverseEliminate P k := by
          show (if h' : t < n then stepMat R ⟨t, h'⟩ else R) = _
          rw [dite_eq_left h]; rfl
        rw [hstep]
        have hkr : k ≤ r := pivotRow_ge R k
        -- P k k ≠ 0 is exactly the pivot hypothesis at step t
        have hpivk : P k k ≠ 0 := hpiv t h
        by_cases hjt : j.val = t
        · -- j is the current pivot column: whole-column elimination zeroes it
          have hjk : j = k := Fin.ext (by rw [hk]; exact hjt)
          rw [hjk] at hij ⊢
          exact eliminate_column_zero P k hpivk i hij
        · -- j is an earlier column (j.val < t): preserved as zero
          have hjlt : j.val < t := by omega
          have hkval : (k : Fin n).val = t := rfl
          have hrge : (k : Fin n).val ≤ r.val := hkr
          have hjnek : j ≠ k := by
            apply Fin.ne_of_val_ne; omega
          have hjner : j ≠ r := by
            apply Fin.ne_of_val_ne; omega
          -- pivot row of P vanishes in column j
          have hPkj : P k j = 0 := by
            have : P k j = R r j := by
              simp [hP, permRows, matrixInverseSwap, Equiv.swap_apply_left]
            rw [this]
            exact ih j hjlt r (Ne.symm hjner)
          -- elimination preserves column j; and P already has zeros there
          rw [eliminate_preserves_zero_column P k j hPkj i]
          -- P i j = R (swap k r i) j = 0 since swap k r i ≠ j
          have hPij : P i j = R (Equiv.swap k r i) j := rfl
          rw [hPij]
          exact ih j hjlt (Equiv.swap k r i)
            (swap_apply_ne hjnek hjner hij)
      · -- t ≥ n: no more columns; the state is unchanged
        have hstep : matrixInverseReduce A (t + 1) = matrixInverseReduce A t := by
          show (if h' : t < n then stepMat (matrixInverseReduce A t) ⟨t, h'⟩
                else matrixInverseReduce A t) = _
          rw [dite_eq_right h]
        rw [hstep]
        have hjt : j.val < t := by
          have := j.isLt; omega
        exact ih j hjt i hij

/-- **The full Gauss–Jordan loop reduces `A` to diagonal form.**  After all
    `n` columns are processed, every off-diagonal entry of
    `matrixInverseReduce A n` is zero (given the nonsingularity side condition that
    each pivot is nonzero).  This is the "reduced form" produced by
     before the final `x_i = b_i / a_ii` back-scaling. -/
theorem reduce_diagonal (A : Fin n → Fin n → ℝ)
    (hpiv : ∀ s : ℕ, ∀ hs : s < n,
      permRows
          (matrixInverseSwap ⟨s, hs⟩ (matrixInversePivotRow (matrixInverseReduce A s) ⟨s, hs⟩))
          (matrixInverseReduce A s) ⟨s, hs⟩ ⟨s, hs⟩ ≠ 0) :
    ∀ i j : Fin n, i ≠ j → matrixInverseReduce A n i j = 0 := by
  intro i j hij
  exact reduce_ReducedUpTo A hpiv n j j.isLt i hij

/-- The mutable data of the algorithm: the matrix and right-hand side are
    advanced together. -/
structure GJEState (n : ℕ) where
  matrix : Fin n → Fin n → ℝ
  rhs : Fin n → ℝ

/-- Swap rows `k` and `r` only in columns `j ≥ k`, exactly matching the
    source instruction `A(k,k:n) ↔ A(r,k:n)`.  Earlier columns are left
    definitionally unchanged. -/
def tailSwapRows (A : Fin n → Fin n → ℝ) (k r : Fin n) :
    Fin n → Fin n → ℝ :=
  fun i j => if k ≤ j then A (Equiv.swap k r i) j else A i j

/-- The simultaneous RHS interchange `b(k) ↔ b(r)` in. -/
def swapRhs (b : Fin n → ℝ) (k r : Fin n) : Fin n → ℝ :=
  fun i => b (Equiv.swap k r i)

/-- Matrix after the source's partial-pivot search and tail-row interchange. -/
noncomputable def tailPivotMatrix (s : GJEState n) (k : Fin n) :
    Fin n → Fin n → ℝ :=
  tailSwapRows s.matrix k (matrixInversePivotRow s.matrix k)

/-- RHS after the same pivot-row interchange. -/
noncomputable def tailPivotRhs (s : GJEState n) (k : Fin n) :
    Fin n → ℝ :=
  swapRhs s.rhs k (matrixInversePivotRow s.matrix k)

/-- The exact multiplier vector formed from the pivoted state. -/
noncomputable def fullMultiplier (s : GJEState n) (k i : Fin n) : ℝ :=
  tailPivotMatrix s k i k / tailPivotMatrix s k k k

/-- One literal loop body of. It performs the max-magnitude
    pivot search, swaps only the matrix tail `k:n`, swaps the RHS entries,
    updates every nonpivot row in columns `k:n`, and updates the same RHS rows
    with the same multiplier. -/
noncomputable def fullStep (s : GJEState n) (k : Fin n) :
    GJEState n where
  matrix := fun i j =>
    if i = k then tailPivotMatrix s k i j
    else if k ≤ j then
      tailPivotMatrix s k i j -
        fullMultiplier s k i * tailPivotMatrix s k k j
    else tailPivotMatrix s k i j
  rhs := fun i =>
    if i = k then tailPivotRhs s k i
    else tailPivotRhs s k i -
      fullMultiplier s k i * tailPivotRhs s k k

@[simp] theorem tailPivotMatrix_before
    (s : GJEState n) (k i j : Fin n) (hj : j < k) :
    tailPivotMatrix s k i j = s.matrix i j := by
  simp [tailPivotMatrix, tailSwapRows, not_le.mpr hj]

/-- The tail swap puts the selected maximum-magnitude entry in position
    `(k,k)`; restricting the swap to `k:n` does not alter pivot semantics. -/
theorem tailPivotMatrix_colmax (s : GJEState n) (k : Fin n) :
    ∀ i : Fin n, k ≤ i →
      |tailPivotMatrix s k i k| ≤
        |tailPivotMatrix s k k k| := by
  intro i hi
  simpa [tailPivotMatrix, tailSwapRows,
    permRows, matrixInverseSwap] using
      pivoted_colmax s.matrix k i hi

/-- A literal Gauss–Jordan step leaves every earlier matrix column
    definitionally unchanged. -/
theorem fullStep_matrix_before
    (s : GJEState n) (k i j : Fin n) (hj : j < k) :
    (fullStep s k).matrix i j = s.matrix i j := by
  by_cases hik : i = k
  · subst i
    simp [fullStep, tailPivotMatrix_before s k k j hj]
  · simp [fullStep, hik, not_le.mpr hj,
      tailPivotMatrix_before s k i j hj]

/-- With a nonzero selected pivot, the full source step zeros every
    off-diagonal entry in the current column. -/
theorem fullStep_current_column_zero
    (s : GJEState n) (k i : Fin n)
    (hpiv : tailPivotMatrix s k k k ≠ 0) (hik : i ≠ k) :
    (fullStep s k).matrix i k = 0 := by
  simp only [fullStep, hik, if_false, le_refl, if_true]
  unfold fullMultiplier
  rw [div_mul_cancel₀ _ hpiv, sub_self]

/-- The RHS update uses exactly the same multiplier as the matrix row update. -/
theorem fullStep_rhs_offpivot
    (s : GJEState n) (k i : Fin n) (hik : i ≠ k) :
    (fullStep s k).rhs i =
      tailPivotRhs s k i -
        fullMultiplier s k i * tailPivotRhs s k k := by
  simp [fullStep, hik]

/-- Run the literal stateful Gauss–Jordan loop for the first `t` columns. -/
noncomputable def fullReduce (s : GJEState n) : ℕ → GJEState n
  | 0 => s
  | (t + 1) =>
      if h : t < n then fullStep (fullReduce s t) ⟨t, h⟩
      else fullReduce s t

/-- The matrix component of a state is reduced in its first `t` columns. -/
def fullReducedUpTo (t : ℕ) (s : GJEState n) : Prop :=
  ∀ j : Fin n, j.val < t → ∀ i : Fin n, i ≠ j → s.matrix i j = 0

/-- The literal stateful loop reaches reduced form, assuming each selected
    pivot is nonzero.  This hypothesis is the operational meaning of the
    source phrase "GJE successfully computes"; it is not inferred here from a
    target-equivalent conclusion. -/
theorem fullReduce_ReducedUpTo (s : GJEState n)
    (hpiv : ∀ t : ℕ, ∀ ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    ∀ t : ℕ, fullReducedUpTo t (fullReduce s t) := by
  intro t
  induction t with
  | zero =>
      intro j hj
      exact absurd hj (by omega)
  | succ t ih =>
      intro j hj i hij
      by_cases ht : t < n
      · let k : Fin n := ⟨t, ht⟩
        have hstep : fullReduce s (t + 1) =
            fullStep (fullReduce s t) k := by
          simp [fullReduce, ht, k]
        rw [hstep]
        by_cases hjt : j.val = t
        · have hjk : j = k := Fin.ext hjt
          subst j
          exact fullStep_current_column_zero
            (fullReduce s t) k i (hpiv t ht) hij
        · have hjlt : j.val < t := by omega
          have hjk : j < k := hjlt
          rw [fullStep_matrix_before (fullReduce s t) k i j hjk]
          exact ih j hjlt i hij
      · have hstep : fullReduce s (t + 1) = fullReduce s t := by
          simp [fullReduce, ht]
        rw [hstep]
        have hjlt : j.val < t := by
          have := j.isLt
          omega
        exact ih j hjlt i hij

/-- After all `n` loop iterations, the literal Gauss–Jordan matrix state is
    diagonal. -/
theorem fullReduce_diagonal (s : GJEState n)
    (hpiv : ∀ t : ℕ, ∀ ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    ∀ i j : Fin n, i ≠ j → (fullReduce s n).matrix i j = 0 := by
  intro i j hij
  exact fullReduce_ReducedUpTo s hpiv n j j.isLt i hij

/-- The final source instruction `xᵢ = bᵢ/aᵢᵢ`. -/
noncomputable def matrixInverseFullSolution (s : GJEState n) : Fin n → ℝ :=
  fun i =>
    (fullReduce s n).rhs i / (fullReduce s n).matrix i i

/-- Successful final scaling solves every diagonal equation exactly. -/
theorem fullSolution_diag_equation (s : GJEState n) (i : Fin n)
    (hdiag : (fullReduce s n).matrix i i ≠ 0) :
    matrixInverseFullSolution s i * (fullReduce s n).matrix i i =
      (fullReduce s n).rhs i := by
  unfold matrixInverseFullSolution
  exact div_mul_cancel₀ _ hdiag

end MatrixInverseAnalysis
end NumStability

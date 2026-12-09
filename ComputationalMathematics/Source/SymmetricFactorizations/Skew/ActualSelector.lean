import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.InertiaAndPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.Basic
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.RookPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.Tridiagonal
import ComputationalMathematics.Source.SymmetricFactorizations.Aasen.Factorization
import ComputationalMathematics.Source.SymmetricFactorizations.Skew.SkewSymmetric

/-!
# SkewActualSelector

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Actual skew-pivot argmax and permutation

This module replaces the scalar-only `SkewBunchPivotChoice` interface by a
finite matrix selector.  It chooses the printed pair `(p,q)`, proves the
argmax property, and constructs the symmetric row/column permutation that
moves `q` and `p` to the first two positions.
-/

namespace NumStability

/-- Eligible score for the pair `(q,p)` in. The source scans
column zero below the diagonal and column one strictly below its diagonal. -/
noncomputable def skewPairScore {n : ℕ}
    (A : Fin n → Fin n → ℝ) (qp : Fin n × Fin n) : ℝ :=
  if qp.1.val < 2 ∧ qp.1.val < qp.2.val then |A qp.2 qp.1| else 0

/-- The deterministic finite argmax pair `(q,p)` for. -/
noncomputable def skewPairArgmax {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Fin n × Fin n :=
  (Finset.exists_max_image Finset.univ (skewPairScore A)
    ⟨(⟨0, lt_of_lt_of_le (by omega) hn2⟩,
       ⟨1, lt_of_lt_of_le (by omega) hn2⟩), Finset.mem_univ _⟩).choose

/-- The selected lower index `q`. -/
noncomputable def skewPivotQ {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Fin n :=
  (skewPairArgmax hn2 A).1

/-- The selected upper index `p`. -/
noncomputable def skewPivotP {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Fin n :=
  (skewPairArgmax hn2 A).2

/-- Magnitude of the selected skew pivot. -/
noncomputable def skewPivotMagnitude {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  skewPairScore A (skewPairArgmax hn2 A)

/-- The chosen pair dominates every eligible entry in the two printed
columns. -/
theorem skewPairArgmax_spec {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) (q p : Fin n) :
    skewPairScore A (q, p) ≤
      skewPivotMagnitude hn2 A := by
  exact ((Finset.exists_max_image Finset.univ
    (skewPairScore A)
    ⟨(⟨0, lt_of_lt_of_le (by omega) hn2⟩,
       ⟨1, lt_of_lt_of_le (by omega) hn2⟩), Finset.mem_univ _⟩).choose_spec.2
      (q, p) (Finset.mem_univ _))

/-- A positive selected magnitude certifies the source ordering
`q < 2` and `q < p`. -/
theorem skewPairArgmax_indices_of_pos {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ)
    (hpos : 0 < skewPivotMagnitude hn2 A) :
    (skewPivotQ hn2 A).val < 2 ∧
      (skewPivotQ hn2 A).val <
        (skewPivotP hn2 A).val := by
  let qp := skewPairArgmax hn2 A
  by_contra hbad
  have hbad' : ¬ (qp.1.val < 2 ∧ qp.1.val < qp.2.val) := by
    simpa [qp, skewPivotQ, skewPivotP] using hbad
  have hbadArg :
      ¬ ((skewPairArgmax hn2 A).1.val < 2 ∧
        (skewPairArgmax hn2 A).1.val <
          (skewPairArgmax hn2 A).2.val) := by
    simpa [qp] using hbad'
  have hz : skewPivotMagnitude hn2 A = 0 := by
    unfold skewPivotMagnitude skewPairScore
    rw [ite_eq_right hbadArg]
  linarith

/-- The selected magnitude is exactly the magnitude of the selected entry
when it is positive. -/
theorem skewPivotMagnitude_eq_abs_entry_of_pos {n : ℕ}
    (hn2 : 2 ≤ n) (A : Fin n → Fin n → ℝ)
    (hpos : 0 < skewPivotMagnitude hn2 A) :
    skewPivotMagnitude hn2 A =
      |A (skewPivotP hn2 A)
        (skewPivotQ hn2 A)| := by
  have hidx := skewPairArgmax_indices_of_pos hn2 A hpos
  let qp := skewPairArgmax hn2 A
  have hidx' : qp.1.val < 2 ∧ qp.1.val < qp.2.val := by
    simpa [qp, skewPivotQ, skewPivotP] using hidx
  simp [skewPivotMagnitude, skewPivotQ,
    skewPivotP, skewPairScore, qp, hidx']

/-- Source test `||A(2:n,1)||_infinity = 0`. -/
def symmetricFactorFirstColumnTailZero {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ p : Fin n,
    p ≠ (⟨0, lt_of_lt_of_le (by omega) hn2⟩ : Fin n) →
      A p ⟨0, lt_of_lt_of_le (by omega) hn2⟩ = 0

/-- If the first column tail is nonzero, the actual two-column argmax has
positive magnitude. -/
theorem skewPivotMagnitude_pos_of_firstColumnTail_ne_zero
    {n : ℕ} (hn2 : 2 ≤ n) (A : Fin n → Fin n → ℝ)
    (hzero : ¬ symmetricFactorFirstColumnTailZero hn2 A) :
    0 < skewPivotMagnitude hn2 A := by
  classical
  simp only [symmetricFactorFirstColumnTailZero] at hzero
  push_neg at hzero
  obtain ⟨p, hpne, hpnz⟩ := hzero
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by omega) hn2⟩
  have hpval : 0 < p.val := by
    have : p.val ≠ 0 := by
      intro hv
      exact hpne (Fin.ext hv)
    omega
  have hscore :
      skewPairScore A (i₀, p) = |A p i₀| := by
    simp [skewPairScore, i₀, hpval]
  have hle := skewPairArgmax_spec hn2 A i₀ p
  rw [hscore] at hle
  have habs : 0 < |A p i₀| := abs_pos.mpr hpnz
  exact lt_of_lt_of_le habs hle

/-- The actual pivot size returned by. -/
noncomputable def skewActualPivotSize {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : PivotSize := by
  classical
  exact if symmetricFactorFirstColumnTailZero hn2 A then PivotSize.one
    else PivotSize.two

/-- actual decision correctness.** The finite selector
produces the existing source pivot predicate without assuming a pivot
magnitude or a branch. -/
theorem skewActualPivotChoice_spec {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) :
    skewBunchPivotChoice
      (symmetricFactorFirstColumnTailZero hn2 A)
      (skewPivotMagnitude hn2 A)
      (skewActualPivotSize hn2 A) := by
  classical
  by_cases hzero : symmetricFactorFirstColumnTailZero hn2 A
  · exact Or.inl ⟨hzero, by simp [skewActualPivotSize, hzero]⟩
  · exact Or.inr ⟨hzero,
      skewPivotMagnitude_pos_of_firstColumnTail_ne_zero hn2 A hzero,
      by simp [skewActualPivotSize, hzero]⟩

/-- The actual selected pivot dominates every candidate in the first source
column. -/
theorem skewPivot_dominates_column_zero {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) (p : Fin n) (hp : 0 < p.val) :
    |A p ⟨0, lt_of_lt_of_le (by omega) hn2⟩| ≤
      skewPivotMagnitude hn2 A := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by omega) hn2⟩
  have h := skewPairArgmax_spec hn2 A i₀ p
  simpa [skewPairScore, i₀, hp] using h

/-- The actual selected pivot dominates every candidate strictly below the
diagonal in the second source column. -/
theorem skewPivot_dominates_column_one {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) (p : Fin n) (hp : 1 < p.val) :
    |A p ⟨1, lt_of_lt_of_le (by omega) hn2⟩| ≤
      skewPivotMagnitude hn2 A := by
  let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by omega) hn2⟩
  have h := skewPairArgmax_spec hn2 A i₁ p
  simpa [skewPairScore, i₁, hp] using h

/-- The source permutation, represented directly as a finite equivalence.
Its value at new index zero is `q`, and at new index one is `p`. -/
noncomputable def skewActualPerm {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Equiv.Perm (Fin n) :=
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by omega) hn2⟩
  let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by omega) hn2⟩
  let q := skewPivotQ hn2 A
  let p := skewPivotP hn2 A
  (Equiv.swap i₁ p).trans (Equiv.swap i₀ q)

/-- The matrix after the two symmetric interchanges in. -/
noncomputable def skewActualPermutedMatrix {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => A (skewActualPerm hn2 A i)
    (skewActualPerm hn2 A j)

/-- Skew symmetry is preserved by the actual symmetric permutation. -/
theorem skewActualPermutedMatrix_isSkew {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) (hA : isSkewSymmetric n A) :
    isSkewSymmetric n
      (skewActualPermutedMatrix hn2 A) := by
  intro i j
  exact hA _ _

/-- The returned row/column map is a genuine permutation. -/
theorem skewActualPerm_injective {n : ℕ} (hn2 : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) :
    Function.Injective (skewActualPerm hn2 A) :=
  (skewActualPerm hn2 A).injective

end NumStability

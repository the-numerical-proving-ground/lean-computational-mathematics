import ComputationalMathematics.Source.MatrixEquations.QuasiTriangular.Solve
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.InertiaAndPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.Basic
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.RookPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.Tridiagonal
import ComputationalMathematics.Source.SymmetricFactorizations.Aasen.Factorization
import ComputationalMathematics.Source.SymmetricFactorizations.Skew.SkewSymmetric

/-!
# BunchKaufmanActualSelector

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Actual finite first-pivot selector

The predicate `BunchKaufmanPartialPivotCase` records the four scalar pivot
tests. This module computes the column maxima, maximizing row, and symmetric
interchange from a finite matrix for the recursive Bunch–Kaufman algorithm.
-/

namespace NumStability

open Wave15

/-- The leading index of a nonempty finite matrix. -/
def firstIndex {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- All rows attaining the first-column off-diagonal maximum.  The leading
diagonal entry is replaced by zero, exactly 's definition
of the first subdiagonal maximum. -/
noncomputable def bunchKaufmanFirstColumnMaximizers {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j =>
    |if j = firstIndex hn then 0
      else A j (firstIndex hn)| =
        rookColumnMax A (firstIndex hn)

theorem bunchKaufmanFirstColumnMaximizers_nonempty {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    (bunchKaufmanFirstColumnMaximizers hn A).Nonempty := by
  let i₀ := firstIndex hn
  let r₀ := rookColumnArgmax A i₀
  refine ⟨r₀, ?_⟩
  simp only [bunchKaufmanFirstColumnMaximizers,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change |if r₀ = i₀ then 0 else A r₀ i₀| =
    rookColumnMax A i₀
  rfl

/-- The row `r` in the algorithm: the *first* (least-indexed) row
attaining the first-column off-diagonal maximum. -/
noncomputable def bunchKaufmanMaxRow {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) : Fin n :=
  (bunchKaufmanFirstColumnMaximizers hn A).min'
    (bunchKaufmanFirstColumnMaximizers_nonempty hn A)

theorem bunchKaufmanMaxRow_mem_firstColumnMaximizers {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    bunchKaufmanMaxRow hn A ∈
      bunchKaufmanFirstColumnMaximizers hn A := by
  exact Finset.min'_mem _ _

/-- `ω₁`, the largest subdiagonal magnitude in the first column. -/
noncomputable def bunchKaufmanOmegaOne {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  rookColumnMax A (firstIndex hn)

/-- `ωᵣ`, the largest off-diagonal magnitude in the selected column `r`. -/
noncomputable def bunchKaufmanOmegaRow {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  rookColumnMax A (bunchKaufmanMaxRow hn A)

/-- The finite matrix-level branch selected by the tests printed in
-/
noncomputable def bunchKaufmanFirstBranch {n : ℕ} (hn : 0 < n)
    (α : ℝ) (A : Fin n → Fin n → ℝ) : BunchKaufmanCase :=
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  let ω₁ := bunchKaufmanOmegaOne hn A
  let ωr := bunchKaufmanOmegaRow hn A
  if ω₁ = 0 then BunchKaufmanCase.noAction
  else if |A i₀ i₀| ≥ α * ω₁ then BunchKaufmanCase.case1
  else if |A i₀ i₀| * ωr ≥ α * ω₁ ^ 2 then BunchKaufmanCase.case2
  else if |A r r| ≥ α * ωr then BunchKaufmanCase.case3
  else BunchKaufmanCase.case4

/-- The selected row really maximizes the off-diagonal magnitudes in the
first column. -/
theorem bunchKaufmanOmegaOne_spec {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (j : Fin n) :
    |if j = firstIndex hn then 0
      else A j (firstIndex hn)| ≤
        bunchKaufmanOmegaOne hn A := by
  exact rookColumnMax_spec A (firstIndex hn) j

/-- `ω₁` is nonnegative. -/
theorem bunchKaufmanOmegaOne_nonneg {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    0 ≤ bunchKaufmanOmegaOne hn A := by
  unfold bunchKaufmanOmegaOne rookColumnMax
  exact abs_nonneg _

/-- The selected row attains the off-diagonal maximum, including in the
zero-column case where the selected row may be the leading row. -/
theorem bunchKaufmanMaxRow_attains_omegaOne_if {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    |if bunchKaufmanMaxRow hn A = firstIndex hn then 0
      else A (bunchKaufmanMaxRow hn A)
        (firstIndex hn)| =
      bunchKaufmanOmegaOne hn A := by
  have hmem :=
    bunchKaufmanMaxRow_mem_firstColumnMaximizers hn A
  exact (Finset.mem_filter.mp hmem).2

/-- Source tie rule: every row attaining `ω₁` has index at least the selected
row. -/
theorem bunchKaufmanMaxRow_le_of_attains_omegaOne {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (j : Fin n)
    (hj : |if j = firstIndex hn then 0
      else A j (firstIndex hn)| =
        bunchKaufmanOmegaOne hn A) :
    bunchKaufmanMaxRow hn A ≤ j := by
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

/-- A nonzero first-column maximum forces the maximizing row to be genuinely
subdiagonal. -/
theorem bunchKaufmanMaxRow_ne_first_of_omegaOne_ne_zero
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hω : bunchKaufmanOmegaOne hn A ≠ 0) :
    bunchKaufmanMaxRow hn A ≠ firstIndex hn := by
  intro hr
  apply hω
  have hattain := bunchKaufmanMaxRow_attains_omegaOne_if hn A
  rw [hr] at hattain
  simpa using hattain.symm

/-- At a nonzero column, the chosen matrix entry attains `ω₁`. -/
theorem bunchKaufmanMaxRow_attains_omegaOne
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hω : bunchKaufmanOmegaOne hn A ≠ 0) :
    |A (bunchKaufmanMaxRow hn A)
        (firstIndex hn)| =
      bunchKaufmanOmegaOne hn A := by
  have hr := bunchKaufmanMaxRow_ne_first_of_omegaOne_ne_zero
    hn A hω
  simpa [hr] using bunchKaufmanMaxRow_attains_omegaOne_if hn A

/-- actual branch correctness.** The branch computed from
the finite argmax data satisfies exactly the existing source decision
predicate.  No branch condition is supplied as a hypothesis. -/
theorem bunchKaufmanFirstBranch_spec {n : ℕ} (hn : 0 < n)
    (α : ℝ) (A : Fin n → Fin n → ℝ) :
    bunchKaufmanPartialPivotCase α
      (A (firstIndex hn) (firstIndex hn))
      (A (bunchKaufmanMaxRow hn A)
        (bunchKaufmanMaxRow hn A))
      (bunchKaufmanOmegaOne hn A)
      (bunchKaufmanOmegaRow hn A)
      (bunchKaufmanFirstBranch hn α A) := by
  classical
  unfold bunchKaufmanFirstBranch
  dsimp only
  split_ifs with hzero hcase1 hcase2 hcase3
  · simpa [bunchKaufmanPartialPivotCase,
      BunchKaufmanPartialPivotCase] using hzero
  · exact ⟨hzero, hcase1⟩
  · exact ⟨hzero, lt_of_not_ge hcase1, hcase2⟩
  · exact ⟨hzero, lt_of_not_ge hcase1, lt_of_not_ge hcase2, hcase3⟩
  · exact ⟨hzero, lt_of_not_ge hcase1, lt_of_not_ge hcase2,
      lt_of_not_ge hcase3⟩

/-- Pivot width returned by the actual first-stage selector.  The no-action
case is represented by width one only as a total default; callers stop rather
than eliminate in that branch. -/
def bunchKaufmanBranchPivotSize : BunchKaufmanCase → PivotSize
  | BunchKaufmanCase.case4 => PivotSize.two
  | _ => PivotSize.one

/-- The symmetric interchange prescribed by the algorithm for a matrix of
size at least two.  Cases (1) and (2) use the identity, case (3) moves `r` to
the leading position, and case (4) moves `r` to the second position. -/
noncomputable def bunchKaufmanFirstPerm {n : ℕ} (hn2 : 2 ≤ n)
    (α : ℝ) (A : Fin n → Fin n → ℝ) : Equiv.Perm (Fin n) :=
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by omega) hn2⟩
  let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by omega) hn2⟩
  let r := bunchKaufmanMaxRow (lt_of_lt_of_le (by omega) hn2) A
  match bunchKaufmanFirstBranch
      (lt_of_lt_of_le (by omega) hn2) α A with
  | BunchKaufmanCase.case3 => Equiv.swap i₀ r
  | BunchKaufmanCase.case4 => Equiv.swap i₁ r
  | _ => Equiv.refl (Fin n)

/-- Symmetric row/column permutation returned by the actual first-stage
selector. -/
noncomputable def bunchKaufmanFirstPermutedMatrix {n : ℕ}
    (hn2 : 2 ≤ n) (α : ℝ) (A : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j =>
    A (bunchKaufmanFirstPerm hn2 α A i)
      (bunchKaufmanFirstPerm hn2 α A j)

/-- The returned map is a genuine permutation, so the matrix transformation
cannot silently identify two rows or columns. -/
theorem bunchKaufmanFirstPerm_injective {n : ℕ} (hn2 : 2 ≤ n)
    (α : ℝ) (A : Fin n → Fin n → ℝ) :
    Function.Injective (bunchKaufmanFirstPerm hn2 α A) :=
  (bunchKaufmanFirstPerm hn2 α A).injective

/-- Symmetry is preserved by the actual interchange. -/
theorem bunchKaufmanFirstPermutedMatrix_symmetric {n : ℕ}
    (hn2 : 2 ≤ n) (α : ℝ) (A : Fin n → Fin n → ℝ)
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix
      (bunchKaufmanFirstPermutedMatrix hn2 α A) := by
  intro i j
  exact hA _ _

/-! ## An actual GEPP solve for a selected case-(4) pivot -/

/-- The selected case-(4) pivot block, in the source variable order
`(first,r)`. -/
noncomputable def bunchKaufmanSelectedTwoBlock {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) : Fin 2 → Fin 2 → ℝ :=
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  fun i j =>
    Fin.cases (Fin.cases (A i₀ i₀) (fun _ => A i₀ r) j)
      (fun _ => Fin.cases (A r i₀) (fun _ => A r r) j) i

/-- The actual two-step GEPP solve used for a selected case-(4) pivot.  The
two equations are swapped so the maximum-magnitude off-diagonal entry is the
first scalar pivot; the unknowns remain ordered `(first,r)`. -/
noncomputable def flSelectedTwoByTwoSolve (fp : FPModel)
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    Fin 2 → ℝ :=
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  let xy := fl_solve2x2 fp
    (A r i₀) (A r r) (A i₀ i₀) (A i₀ r) (z r) (z i₀)
  fun p => Fin.cases xy.1 (fun _ => xy.2) p

/-- The computed second GEPP pivot for the actual selected case-(4) solve. -/
noncomputable def flSelectedTwoByTwoSecondPivot (fp : FPModel)
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) : ℝ :=
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  flSolve2x2SecondPivot fp
    (A r i₀) (A r r) (A i₀ i₀) (A i₀ r)

/-- A selected case-(4) pivot satisfies the growth condition required by the
actual two-step GEPP kernel.  This is derived from the two failed Algorithm
11.2 diagonal tests and the finite argmax equality. -/
theorem case4_selected_fill_bound {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4) :
    let i₀ := firstIndex hn
    let r := bunchKaufmanMaxRow hn A
    |A i₀ i₀| * |A r r| ≤ |A r i₀| * |A i₀ r| := by
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  let ω₁ := bunchKaufmanOmegaOne hn A
  let ωr := bunchKaufmanOmegaRow hn A
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  rcases hcase with ⟨hωne, _hfirst, hprod, hdiag⟩
  have hω0 : 0 ≤ ω₁ := by
    exact bunchKaufmanOmegaOne_nonneg hn A
  have hα0 : 0 < symmetricFactorBunchParlettAlpha := by
    simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
  have hα1 : symmetricFactorBunchParlettAlpha < 1 := by
    simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_lt_one
  have hattain : |A r i₀| = ω₁ := by
    exact bunchKaufmanMaxRow_attains_omegaOne hn A hωne
  have hdiag_le : |A r r| ≤ symmetricFactorBunchParlettAlpha * ωr :=
    le_of_lt hdiag
  have hfirst_nonneg : 0 ≤ |A i₀ i₀| := abs_nonneg _
  have hstep1 :
      |A i₀ i₀| * |A r r| ≤
        |A i₀ i₀| * (symmetricFactorBunchParlettAlpha * ωr) :=
    mul_le_mul_of_nonneg_left hdiag_le hfirst_nonneg
  have hstep2 :
      |A i₀ i₀| * (symmetricFactorBunchParlettAlpha * ωr) <
        symmetricFactorBunchParlettAlpha ^ 2 * ω₁ ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hprod hα0
    nlinarith
  have hαsq : symmetricFactorBunchParlettAlpha ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (symmetricFactorBunchParlettAlpha - 1)]
  have hstep3 :
      symmetricFactorBunchParlettAlpha ^ 2 * ω₁ ^ 2 ≤ ω₁ ^ 2 :=
    by simpa using mul_le_mul_of_nonneg_right hαsq (sq_nonneg ω₁)
  dsimp only
  calc
    |A i₀ i₀| * |A r r| ≤
        |A i₀ i₀| * (symmetricFactorBunchParlettAlpha * ωr) := hstep1
    _ ≤ symmetricFactorBunchParlettAlpha ^ 2 * ω₁ ^ 2 := le_of_lt hstep2
    _ ≤ ω₁ ^ 2 := hstep3
    _ = |A r i₀| * |A i₀ r| := by
      rw [hA i₀ r, hattain]
      ring

/-- case (4), actual tridiagonal solve backward-error producer.** For the
matrix-selected pivot, an actual rounded two-step GEPP solve returns a
componentwise perturbation `|Delta E| <= 36 u |E|`.  The only run-domain
hypothesis is that the computed second scalar pivot is nonzero.  No solve
residual or perturbation conclusion is assumed. -/
theorem flSelectedTwoByTwoSolve_selected_tridiagonal (fp : FPModel)
    (hval9 : gammaValid fp 9) (hsmall9 : (9 : ℝ) * fp.u ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hA : IsSymmetricFiniteMatrix A) (z : Fin n → ℝ)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp hn A ≠ 0) :
    ∃ ΔE : Fin 2 → Fin 2 → ℝ,
      twoByTwoPivotSolveStable fp.u 36
        (bunchKaufmanSelectedTwoBlock hn A) ΔE ∧
      ∀ p : Fin 2,
        ∑ q : Fin 2,
          (bunchKaufmanSelectedTwoBlock hn A p q + ΔE p q) *
            flSelectedTwoByTwoSolve fp hn A z q =
          z (Fin.cases (firstIndex hn)
            (fun _ => bunchKaufmanMaxRow hn A) p) := by
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  have hpivot_abs :=
    bunchKaufmanMaxRow_attains_omegaOne hn A hcase.1
  have hpivot : A r i₀ ≠ 0 := by
    intro hz
    have : bunchKaufmanOmegaOne hn A = 0 := by
      rw [← hpivot_abs, hz, abs_zero]
    exact hcase.1 this
  have hfill : |A i₀ i₀| * |A r r| ≤ |A r i₀| * |A i₀ r| :=
    case4_selected_fill_bound hn A hA hbranch
  obtain ⟨Δ10, Δ11, Δ00, Δ01, hΔ10, hΔ11, hΔ00, hΔ01,
      hrowR, hrow0⟩ :=
    fl_solve2x2_backward_error_componentwise fp
      (A r i₀) (A r r) (A i₀ i₀) (A i₀ r) (z r) (z i₀) 1
      hpivot hsecond (by norm_num) (by simpa using hfill) hval9
  let ΔE : Fin 2 → Fin 2 → ℝ := fun i j =>
    Fin.cases (Fin.cases Δ00 (fun _ => Δ01) j)
      (fun _ => Fin.cases Δ10 (fun _ => Δ11) j) i
  have hgamma : (1 + (1 : ℝ)) * gamma fp 9 ≤ 36 * fp.u := by
    have hg := gamma_le_two_mul_n_u_of_nu_le_half fp 9 hsmall9
    norm_num at hg ⊢
    linarith
  refine ⟨ΔE, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact le_trans hΔ00
        (mul_le_mul_of_nonneg_right hgamma (abs_nonneg _))
    · exact le_trans hΔ01
        (mul_le_mul_of_nonneg_right hgamma (abs_nonneg _))
    · exact le_trans hΔ10
        (mul_le_mul_of_nonneg_right hgamma (abs_nonneg _))
    · exact le_trans hΔ11
        (mul_le_mul_of_nonneg_right hgamma (abs_nonneg _))
  · intro p
    fin_cases p
    · rw [Fin.sum_univ_two]
      simpa [ΔE, bunchKaufmanSelectedTwoBlock,
        flSelectedTwoByTwoSolve, i₀, r] using! hrow0
    · rw [Fin.sum_univ_two]
      simpa [ΔE, bunchKaufmanSelectedTwoBlock,
        flSelectedTwoByTwoSolve, i₀, r] using! hrowR

end NumStability

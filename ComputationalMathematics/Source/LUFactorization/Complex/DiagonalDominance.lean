import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.BlockMatrices
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.PositiveDefinite
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LU.SpecialMatrices
import ComputationalMathematics.Algorithms.LU.Tridiagonal
import ComputationalMathematics.Algorithms.LU.TridiagonalCond
import ComputationalMathematics.Algorithms.LU.TridiagonalRecurrence
import ComputationalMathematics.Analysis.FirstOrder.FixedPrecision
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseMaximum
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance

/-!
# ComplexClosure

Canonical source-correspondence owner destination-DAG layer 10.
-/

namespace NumStability

open scoped BigOperators
open ComplexConjugate
open Matrix

/-- Complex row diagonal dominance, with the source modulus convention. -/
def ComplexRowDiagDominant {n : ℕ}
    (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ i : Fin n, (∑ j : Fin n, if i = j then 0 else ‖A i j‖) ≤ ‖A i i‖

/-- Complex column diagonal dominance, equivalently row dominance of `Aᴴ` at
the level of moduli. -/
def ComplexColDiagDominant {n : ℕ}
    (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ j : Fin n, (∑ i : Fin n, if i = j then 0 else ‖A i j‖) ≤ ‖A j j‖

/-- Function-shaped complex transpose.  Conjugation is immaterial for the
diagonal-dominance and GE argument because every comparison uses `‖·‖`. -/
def complexTranspose {n : ℕ} (A : Fin n → Fin n → ℂ) :
    Fin n → Fin n → ℂ := fun i j => A j i

theorem complexRowDiagDominant_transpose_iff_colDiagDominant {n : ℕ}
    (A : Fin n → Fin n → ℂ) :
    ComplexRowDiagDominant (complexTranspose A) ↔
      ComplexColDiagDominant A := by
  constructor <;> intro h i <;>
    simpa [ComplexRowDiagDominant, ComplexColDiagDominant,
      complexTranspose, eq_comm] using h i

/-- A complex partial-pivoting choice maximizes the modulus in the first
active column. -/
def complexPartialPivotChoice {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1)) : Prop :=
  ∀ i : Fin (m + 1), ‖A i 0‖ ≤ ‖A r 0‖

theorem exists_complexPartialPivotChoice {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℂ) :
    ∃ r : Fin (m + 1), complexPartialPivotChoice A r := by
  classical
  obtain ⟨r, _hr, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
      (fun i : Fin (m + 1) => ‖A i 0‖) (Finset.univ_nonempty_iff.mpr ⟨0⟩)
  exact ⟨r, fun i => hmax i (Finset.mem_univ i)⟩

theorem complexPartialPivotChoice_pivot_ne_zero_of_column {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1))
    (hchoice : complexPartialPivotChoice A r)
    (hcol : ∃ i : Fin (m + 1), A i 0 ≠ 0) : A r 0 ≠ 0 := by
  obtain ⟨i, hi⟩ := hcol
  intro hr
  have hle : ‖A i 0‖ ≤ 0 := by simpa [hr] using hchoice i
  exact hi (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

theorem complexPartialPivot_multiplier_norm_le_one {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℂ) (r i : Fin (m + 1))
    (hchoice : complexPartialPivotChoice A r)
    (hpivot : A r 0 ≠ 0) :
    ‖A i 0 / A r 0‖ ≤ 1 := by
  have hden : 0 < ‖A r 0‖ := norm_pos_iff.mpr hpivot
  rw [norm_div, div_le_iff₀ hden]
  simpa using hchoice i

/-- Row permutation that exposes the selected complex partial pivot. -/
def complexRowPermuted {n : ℕ} (A : Fin n → Fin n → ℂ)
    (σ : Fin n → Fin n) : Fin n → Fin n → ℂ := fun i j => A (σ i) j

/-- The exact first active matrix after selecting row `r`, swapping it with
row zero, and performing one complex Schur-complement update. -/
noncomputable def complexPartialSchur {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1)) :
    Fin m → Fin m → ℂ :=
  complexFirstSchurComplement
    (complexRowPermuted A (firstPivotRowSwap r))

/-- Complex max-entry growth formed from a final/reduced complex matrix. -/
noncomputable def complexGrowthFactor {n : ℕ} (hn : 0 < n)
    (A G : Fin n → Fin n → ℂ) : ℝ :=
  complexMaxEntryNorm hn G /
    complexMaxEntryNorm hn A

lemma complexMaxEntryNorm_pos_of_det_ne_zero {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℂ)
    (hdet : Matrix.det (Matrix.of A : Matrix (Fin n) (Fin n) ℂ) ≠ 0) :
    0 < complexMaxEntryNorm hn A := by
  have hnonneg := complexMaxEntryNorm_nonneg hn A
  rw [lt_iff_le_and_ne]
  refine ⟨hnonneg, ?_⟩
  intro hzero
  have hall : ∀ i j : Fin n, A i j = 0 := by
    intro i j
    apply norm_eq_zero.mp
    apply le_antisymm
    · exact le_trans
        (entry_norm_le_complexMaxEntryNorm hn A i j)
        (le_of_eq hzero.symm)
    · exact norm_nonneg _
  apply hdet
  have hmat : (Matrix.of A : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    ext i j
    exact hall i j
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hmat, Matrix.det_zero]
  exact ⟨⟨0, hn⟩⟩

/-- The source `θ ≤ n` statement over `ℂ`, with the inverse exposed by its
right-inverse identity. -/
theorem complex_theta_le_card_of_rightInverse {n : ℕ} (hn : 0 < n)
    (A A_inv : Fin n → Fin n → ℂ)
    (hRight : ComplexIsRightInverse n A A_inv)
    (hA : 0 < complexMaxEntryNorm hn A)
    (hAinv : 0 < complexMaxEntryNorm hn A_inv) :
    1 / (complexMaxEntryNorm hn A *
      complexMaxEntryNorm hn A_inv) ≤ (n : ℝ) := by
  exact theta_le_card_complex hn A A_inv ⟨0, hn⟩ hA hAinv
    (hRight ⟨0, hn⟩ ⟨0, hn⟩)

/-- complex and source-strength.** For *any* row and
column permutations whose permuted matrix has the displayed exact LU
factorization, its GE-without-pivoting upper factor has growth at least
`θ = (max |A| max |A⁻¹|)⁻¹`.  No complete-pivoting choice is assumed. -/
theorem complex_growth_factor_ge_theta_of_permutedLU {n : ℕ}
    (hn : 0 < n)
    (A A_inv L U : Fin n → Fin n → ℂ)
    (sigma tau : Fin n → Fin n)
    (hLU : ComplexCompletePermutedLUFactSpec n A L U sigma tau)
    (hRight : ComplexIsRightInverse n A A_inv)
    (hA : 0 < complexMaxEntryNorm hn A)
    (hAinv : 0 < complexMaxEntryNorm hn A_inv) :
    1 / (complexMaxEntryNorm hn A *
      complexMaxEntryNorm hn A_inv) ≤
      complexGrowthFactor hn A U := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hn).elim
  | succ m =>
      let last : Fin (m + 1) := Fin.last m
      let u : ℂ := U last last
      have hprod : u * A_inv (tau last) (sigma last) = 1 := by
        simpa [u, last] using
          complex_finalPivot_mul_inverse_entry_eq_one_of_completePermutedLUFactSpec
            A A_inv L U sigma tau hLU hRight
      have hu : u ≠ 0 := by
        intro hz
        rw [hz] at hprod
        norm_num at hprod
      have huEntry :
          ‖u‖ ≤ complexMaxEntryNorm (Nat.succ_pos m) U := by
        exact entry_norm_le_complexMaxEntryNorm
          (Nat.succ_pos m) U last last
      have huInv : u⁻¹ = A_inv (tau last) (sigma last) :=
        (eq_inv_of_mul_eq_one_right hprod).symm
      simpa [complexGrowthFactor] using
        complexGrowthFactorEntry_ge_inverse_entry_theta
          (Nat.succ_pos m) A A_inv U hA hAinv u
          (norm_pos_iff.mpr hu) huEntry
          ⟨tau last, sigma last, huInv⟩

/-- The complete source package for over `ℂ`: both `θ ≤ n` and
the universal lower bound for an arbitrary admissible `P,Q,LU` certificate. -/
theorem complex_source_theorem {n : ℕ} (hn : 0 < n)
    (A A_inv L U : Fin n → Fin n → ℂ)
    (sigma tau : Fin n → Fin n)
    (hLU : ComplexCompletePermutedLUFactSpec n A L U sigma tau)
    (hRight : ComplexIsRightInverse n A A_inv)
    (hA : 0 < complexMaxEntryNorm hn A)
    (hAinv : 0 < complexMaxEntryNorm hn A_inv) :
    1 / (complexMaxEntryNorm hn A *
        complexMaxEntryNorm hn A_inv) ≤ (n : ℝ) ∧
      1 / (complexMaxEntryNorm hn A *
        complexMaxEntryNorm hn A_inv) ≤
        complexGrowthFactor hn A U :=
  ⟨complex_theta_le_card_of_rightInverse hn A A_inv hRight hA hAinv,
    complex_growth_factor_ge_theta_of_permutedLU
      hn A A_inv L U sigma tau hLU hRight hA hAinv⟩

/-- Exact complex partial-pivoting elimination trace.  `pivot` performs the
actual row swap and Schur update. `skip` is the prescribed singular
case: when the whole active pivot column is zero, elimination of that column
is skipped and GE continues on the trailing submatrix. -/
inductive ComplexPartialPivotGEPPUTrace :
    (n : ℕ) → (Fin n → Fin n → ℂ) → (Fin n → Fin n → ℂ) → Prop
  | done {A U : Fin 0 → Fin 0 → ℂ} :
      ComplexPartialPivotGEPPUTrace 0 A U
  | pivot {m : ℕ} {A : Fin (m + 1) → Fin (m + 1) → ℂ}
      {r : Fin (m + 1)} {U₁ : Fin m → Fin m → ℂ}
      (hchoice : complexPartialPivotChoice A r)
      (hpivot : A r 0 ≠ 0)
      (hnext : ComplexPartialPivotGEPPUTrace m
        (complexPartialSchur A r) U₁) :
      ComplexPartialPivotGEPPUTrace (m + 1) A
        (complexLUFirstStepU
          (complexRowPermuted A (firstPivotRowSwap r)) U₁)
  | skip {m : ℕ} {A : Fin (m + 1) → Fin (m + 1) → ℂ}
      {U₁ : Fin m → Fin m → ℂ}
      (hzero : ∀ i : Fin (m + 1), A i 0 = 0)
      (hnext : ComplexPartialPivotGEPPUTrace m
        (fun i j => A i.succ j.succ) U₁) :
      ComplexPartialPivotGEPPUTrace (m + 1) A
        (complexLUFirstStepU A U₁)

/-- Every complex matrix, singular or nonsingular, has an exact GEPP trace.
This is a finite classical executor: it chooses a maximum-modulus pivot when
the first active column is nonzero and otherwise records the zero-column skip. -/
theorem exists_ComplexPartialPivotGEPPUTrace :
    ∀ {n : ℕ} (A : Fin n → Fin n → ℂ),
      ∃ U : Fin n → Fin n → ℂ,
        ComplexPartialPivotGEPPUTrace n A U := by
  intro n
  induction n with
  | zero =>
      intro A
      exact ⟨A, ComplexPartialPivotGEPPUTrace.done⟩
  | succ m ih =>
      intro A
      classical
      by_cases hcol : ∃ i : Fin (m + 1), A i 0 ≠ 0
      · obtain ⟨r, hchoice⟩ := exists_complexPartialPivotChoice A
        have hpivot :=
          complexPartialPivotChoice_pivot_ne_zero_of_column
            A r hchoice hcol
        obtain ⟨U₁, hnext⟩ := ih (complexPartialSchur A r)
        exact
          ⟨complexLUFirstStepU
            (complexRowPermuted A (firstPivotRowSwap r)) U₁,
            ComplexPartialPivotGEPPUTrace.pivot
              hchoice hpivot hnext⟩
      · push_neg at hcol
        obtain ⟨U₁, hnext⟩ := ih (fun i j => A i.succ j.succ)
        exact ⟨complexLUFirstStepU A U₁,
          ComplexPartialPivotGEPPUTrace.skip hcol hnext⟩

theorem ComplexPartialPivotGEPPUTrace_upper_zero :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ},
      ComplexPartialPivotGEPPUTrace n A U →
      ∀ i j : Fin n, j.val < i.val → U i j = 0 := by
  intro n A U htrace
  induction htrace with
  | done => intro i; exact Fin.elim0 i
  | pivot _hchoice _hpivot _hnext ih =>
      intro i j hij
      by_cases hi : i = 0
      · subst i; exact (Nat.not_lt_zero _ hij).elim
      · by_cases hj : j = 0
        · subst j; simp [complexLUFirstStepU, hi]
        · have hpred : (j.pred hj).val < (i.pred hi).val := by
            have hival := Fin.val_pred i hi
            have hjval := Fin.val_pred j hj
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            omega
          simpa [complexLUFirstStepU, hi, hj] using
            ih (i.pred hi) (j.pred hj) hpred
  | skip _hzero _hnext ih =>
      intro i j hij
      by_cases hi : i = 0
      · subst i; exact (Nat.not_lt_zero _ hij).elim
      · by_cases hj : j = 0
        · subst j; simp [complexLUFirstStepU, hi]
        · have hpred : (j.pred hj).val < (i.pred hi).val := by
            have hival := Fin.val_pred i hi
            have hjval := Fin.val_pred j hj
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            omega
          simpa [complexLUFirstStepU, hi, hj] using
            ih (i.pred hi) (j.pred hj) hpred

/-- A certificate that *every active reduced matrix* in an exact complex GEPP
trace is bounded entrywise by `C`.  This is the literal source-history notion
behind the `max_{i,j,k}|aᵢⱼ⁽ᵏ⁾|`, whereas the final-`U` quotient is only
its convenient terminal consequence. -/
inductive ComplexGEPPActiveHistoryBound (C : ℝ) :
    {n : ℕ} → {A U : Fin n → Fin n → ℂ} →
      ComplexPartialPivotGEPPUTrace n A U → Prop
  | done {A U : Fin 0 → Fin 0 → ℂ} :
      ComplexGEPPActiveHistoryBound C
        (ComplexPartialPivotGEPPUTrace.done (A := A) (U := U))
  | pivot {m : ℕ} {A : Fin (m + 1) → Fin (m + 1) → ℂ}
      {r : Fin (m + 1)} {U₁ : Fin m → Fin m → ℂ}
      {hchoice : complexPartialPivotChoice A r}
      {hpivot : A r 0 ≠ 0}
      {hnext : ComplexPartialPivotGEPPUTrace m
        (complexPartialSchur A r) U₁}
      (hcurrent : ∀ i j : Fin (m + 1), ‖A i j‖ ≤ C)
      (hnextBound : ComplexGEPPActiveHistoryBound C hnext) :
      ComplexGEPPActiveHistoryBound C
        (ComplexPartialPivotGEPPUTrace.pivot
          hchoice hpivot hnext)
  | skip {m : ℕ} {A : Fin (m + 1) → Fin (m + 1) → ℂ}
      {U₁ : Fin m → Fin m → ℂ}
      {hzero : ∀ i : Fin (m + 1), A i 0 = 0}
      {hnext : ComplexPartialPivotGEPPUTrace m
        (fun i j => A i.succ j.succ) U₁}
      (hcurrent : ∀ i j : Fin (m + 1), ‖A i j‖ ≤ C)
      (hnextBound : ComplexGEPPActiveHistoryBound C hnext) :
      ComplexGEPPActiveHistoryBound C
        (ComplexPartialPivotGEPPUTrace.skip hzero hnext)

theorem ComplexGEPPActiveHistoryBound_current {C : ℝ} :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ}
      {htrace : ComplexPartialPivotGEPPUTrace n A U},
      ComplexGEPPActiveHistoryBound C htrace →
      ∀ i j : Fin n, ‖A i j‖ ≤ C := by
  intro n A U htrace hbound
  cases hbound with
  | done => intro i; exact Fin.elim0 i
  | pivot hcurrent _ => exact hcurrent
  | skip hcurrent _ => exact hcurrent

def ComplexUpperHessenberg {n : ℕ}
    (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ i j : Fin n, j.val + 1 < i.val → A i j = 0

def ComplexHessenbergStageBound {n : ℕ}
    (M : ℝ) (k : ℕ) (A : Fin n → Fin n → ℂ) : Prop :=
  (∀ i j : Fin n, i.val = 0 → ‖A i j‖ ≤ (k : ℝ) * M) ∧
    (∀ i j : Fin n, 1 ≤ i.val → ‖A i j‖ ≤ M)

lemma complex_hessenberg_pivot_row_le_one {m : ℕ}
    {A : Fin (m + 1) → Fin (m + 1) → ℂ} {r : Fin (m + 1)}
    (hH : ComplexUpperHessenberg A) (hpivot : A r 0 ≠ 0) :
    r.val ≤ 1 := by
  by_contra h
  have hr : 1 < r.val := Nat.lt_of_not_ge h
  exact hpivot (hH r 0 (by simpa using hr))

lemma complex_partialSchur_tail {m : ℕ}
    {A : Fin (m + 1) → Fin (m + 1) → ℂ} {r : Fin (m + 1)}
    (hH : ComplexUpperHessenberg A) (hr : r.val ≤ 1)
    {i j : Fin m} (hi : 1 ≤ i.val) :
    complexPartialSchur A r i j = A i.succ j.succ := by
  have hswap : firstPivotRowSwap r i.succ = i.succ :=
    hessenberg_firstPivotRowSwap_tail hr hi
  have hbelow : (0 : Fin (m + 1)).val + 1 < i.succ.val := by
    simp only [Fin.val_zero, Fin.val_succ]
    omega
  have hzero : A i.succ 0 = 0 := hH i.succ 0 hbelow
  simp [complexPartialSchur, complexFirstSchurComplement,
    complexRowPermuted, hswap, hzero]

lemma complex_partialSchur_upperHessenberg {m : ℕ}
    {A : Fin (m + 1) → Fin (m + 1) → ℂ} {r : Fin (m + 1)}
    (hH : ComplexUpperHessenberg A) (hpivot : A r 0 ≠ 0) :
    ComplexUpperHessenberg (complexPartialSchur A r) := by
  intro i j hij
  have hr := complex_hessenberg_pivot_row_le_one hH hpivot
  by_cases hi : 1 ≤ i.val
  · rw [complex_partialSchur_tail hH hr hi]
    apply hH
    simp only [Fin.val_succ]
    omega
  · omega

lemma complex_partialSchur_stageBound {m k : ℕ} {M : ℝ}
    {A : Fin (m + 1) → Fin (m + 1) → ℂ} {r : Fin (m + 1)}
    (hH : ComplexUpperHessenberg A)
    (hstage : ComplexHessenbergStageBound M k A)
    (hchoice : complexPartialPivotChoice A r)
    (hpivot : A r 0 ≠ 0) :
    ComplexHessenbergStageBound M (k + 1)
      (complexPartialSchur A r) := by
  let σ := firstPivotRowSwap r
  let B := complexRowPermuted A σ
  have hr : r.val ≤ 1 :=
    complex_hessenberg_pivot_row_le_one hH hpivot
  have hratio : ∀ x : Fin (m + 1), ‖B x 0 / B 0 0‖ ≤ 1 := by
    intro x
    have hraw := complexPartialPivot_multiplier_norm_le_one
      A r (σ x) hchoice hpivot
    simpa [B, complexRowPermuted, σ, firstPivotRowSwap] using hraw
  constructor
  · intro i j hi0
    have hsplit :
        ‖complexPartialSchur A r i j‖ ≤
          ‖B i.succ j.succ‖ + ‖B 0 j.succ‖ := by
      have hterm :
          ‖B i.succ 0 * B 0 j.succ / B 0 0‖ ≤ ‖B 0 j.succ‖ := by
        have heq : B i.succ 0 * B 0 j.succ / B 0 0 =
            (B i.succ 0 / B 0 0) * B 0 j.succ := by ring
        rw [heq, norm_mul]
        simpa using mul_le_mul_of_nonneg_right (hratio i.succ)
          (norm_nonneg (B 0 j.succ))
      calc
        ‖complexPartialSchur A r i j‖ =
            ‖B i.succ j.succ - B i.succ 0 * B 0 j.succ / B 0 0‖ := rfl
        _ ≤ ‖B i.succ j.succ‖ +
              ‖B i.succ 0 * B 0 j.succ / B 0 0‖ :=
            norm_sub_le _ _
        _ ≤ ‖B i.succ j.succ‖ + ‖B 0 j.succ‖ :=
            add_le_add (le_refl _) hterm
    by_cases hr0 : r = 0
    · have hs1 : σ i.succ = i.succ := by
        simp [σ, firstPivotRowSwap, hr0]
      have hs0 : σ (0 : Fin (m + 1)) = 0 := by
        simp [σ, firstPivotRowSwap, hr0]
      have htail : ‖B i.succ j.succ‖ ≤ M := by
        simpa [B, complexRowPermuted, hs1] using
          hstage.2 i.succ j.succ (by simp)
      have hlead : ‖B 0 j.succ‖ ≤ (k : ℝ) * M := by
        simpa [B, complexRowPermuted, hs0] using
          hstage.1 (0 : Fin (m + 1)) j.succ rfl
      calc
        ‖complexPartialSchur A r i j‖
            ≤ ‖B i.succ j.succ‖ + ‖B 0 j.succ‖ := hsplit
        _ ≤ M + (k : ℝ) * M := add_le_add htail hlead
        _ = ((k + 1 : ℕ) : ℝ) * M := by push_cast; ring
    · have hrval : r.val = 1 := by
        have : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
        omega
      have hs1 : σ i.succ = 0 := by
        have heq : i.succ = r := Fin.ext (by simp only [Fin.val_succ]; omega)
        simp [σ, firstPivotRowSwap, heq]
      have hs0 : σ (0 : Fin (m + 1)) = r := by
        simp [σ, firstPivotRowSwap]
      have hlead : ‖B i.succ j.succ‖ ≤ (k : ℝ) * M := by
        simpa [B, complexRowPermuted, hs1] using
          hstage.1 (0 : Fin (m + 1)) j.succ rfl
      have htail : ‖B 0 j.succ‖ ≤ M := by
        simpa [B, complexRowPermuted, hs0] using
          hstage.2 r j.succ (by omega)
      calc
        ‖complexPartialSchur A r i j‖
            ≤ ‖B i.succ j.succ‖ + ‖B 0 j.succ‖ := hsplit
        _ ≤ (k : ℝ) * M + M := add_le_add hlead htail
        _ = ((k + 1 : ℕ) : ℝ) * M := by push_cast; ring
  · intro i j hi
    rw [complex_partialSchur_tail hH hr hi]
    exact hstage.2 i.succ j.succ (by simp)

lemma complex_skip_upperHessenberg {m : ℕ}
    {A : Fin (m + 1) → Fin (m + 1) → ℂ}
    (hH : ComplexUpperHessenberg A) :
    ComplexUpperHessenberg (fun i j => A i.succ j.succ) := by
  intro i j hij
  apply hH
  simp only [Fin.val_succ]
  omega

lemma complex_skip_stageBound {m k : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hk : 0 < k)
    {A : Fin (m + 1) → Fin (m + 1) → ℂ}
    (hstage : ComplexHessenbergStageBound M k A) :
    ComplexHessenbergStageBound M (k + 1)
      (fun i j => A i.succ j.succ) := by
  constructor
  · intro i j _hi
    have htail := hstage.2 i.succ j.succ (by simp)
    have hcoef : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    calc
      ‖A i.succ j.succ‖ ≤ M := htail
      _ = 1 * M := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hcoef hM
  · intro i j _hi
    exact hstage.2 i.succ j.succ (by simp)

lemma complex_initialStageBound {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℂ) :
    ComplexHessenbergStageBound
      (complexMaxEntryNorm hn A) 1 A := by
  constructor
  · intro i j _hi
    simpa using entry_norm_le_complexMaxEntryNorm hn A i j
  · intro i j _hi
    exact entry_norm_le_complexMaxEntryNorm hn A i j

/-- Modulus-envelope theorem for the actual complex GEPP trace.  Starting at
source stage `k`, exposed upper row `i` is bounded by `(k+i)M`.  Both genuine
complex Schur updates and singular zero-column skips are covered. -/
theorem ComplexPartialPivotGEPPUTrace_entry_norm_le_hessenberg :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ},
      ComplexPartialPivotGEPPUTrace n A U →
      ∀ (M : ℝ) (k : ℕ), 0 ≤ M → 0 < k →
        ComplexUpperHessenberg A →
        ComplexHessenbergStageBound M k A →
        ∀ i j : Fin n, ‖U i j‖ ≤ ((k + i.val : ℕ) : ℝ) * M := by
  intro n A U htrace
  induction htrace with
  | done =>
      intro M k hM hk hH hstage i
      exact Fin.elim0 i
  | pivot hchoice hpivot hnext ih =>
      rename_i m A r U₁
      intro M k hM hk hH hstage i j
      let σ := firstPivotRowSwap r
      let B := complexRowPermuted A σ
      by_cases hi : i = 0
      · subst i
        have hrle := complex_hessenberg_pivot_row_le_one hH hpivot
        have hpivrow : ‖B 0 j‖ ≤ (k : ℝ) * M := by
          by_cases hr0 : r = 0
          · simpa [B, complexRowPermuted, σ,
              firstPivotRowSwap, hr0] using
              hstage.1 (0 : Fin (m + 1)) j rfl
          · have hrpos : 1 ≤ r.val := by
              have : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
              omega
            have htail : ‖A r j‖ ≤ M := hstage.2 r j hrpos
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hMle : M ≤ (k : ℝ) * M := by
              calc M = 1 * M := by ring
                _ ≤ (k : ℝ) * M := mul_le_mul_of_nonneg_right hkR hM
            exact le_trans
              (by simpa [B, complexRowPermuted, σ,
                firstPivotRowSwap] using htail) hMle
        simpa [complexLUFirstStepU, B, σ] using hpivrow
      · by_cases hj : j = 0
        · subst j
          have hnonneg : 0 ≤ ((k + i.val : ℕ) : ℝ) * M :=
            mul_nonneg (Nat.cast_nonneg _) hM
          simpa [complexLUFirstStepU, hi] using hnonneg
        · have hHnext :=
            complex_partialSchur_upperHessenberg hH hpivot
          have hstagenext :=
            complex_partialSchur_stageBound hH hstage
              hchoice hpivot
          have hrec := ih M (k + 1) hM (by omega) hHnext hstagenext
            (i.pred hi) (j.pred hj)
          have hidx : (k + 1) + (i.pred hi).val = k + i.val := by
            have hip := Fin.val_pred i hi
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            omega
          have hcast :
              (((k + 1) + (i.pred hi).val : ℕ) : ℝ) =
                ((k + i.val : ℕ) : ℝ) := by exact_mod_cast hidx
          rw [hcast] at hrec
          simpa [complexLUFirstStepU, hi, hj] using hrec

  | skip hzero hnext ih =>
      rename_i m A U₁
      intro M k hM hk hH hstage i j
      by_cases hi : i = 0
      · subst i
        have htop := hstage.1 (0 : Fin (m + 1)) j rfl
        simpa [complexLUFirstStepU] using htop
      · by_cases hj : j = 0
        · subst j
          have hnonneg : 0 ≤ ((k + i.val : ℕ) : ℝ) * M :=
            mul_nonneg (Nat.cast_nonneg _) hM
          simpa [complexLUFirstStepU, hi] using hnonneg
        · have hHnext := complex_skip_upperHessenberg hH
          have hstagenext := complex_skip_stageBound hM hk hstage
          have hrec := ih M (k + 1) hM (by omega) hHnext hstagenext
            (i.pred hi) (j.pred hj)
          have hidx : (k + 1) + (i.pred hi).val = k + i.val := by
            have hip := Fin.val_pred i hi
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            omega
          have hcast :
              (((k + 1) + (i.pred hi).val : ℕ) : ℝ) =
                ((k + i.val : ℕ) : ℝ) := by exact_mod_cast hidx
          rw [hcast] at hrec
          simpa [complexLUFirstStepU, hi, hj] using hrec

/-- Literal reduced-history version of. If `N` is the original
order (`k + activeOrder = N + 1`), every entry of every complex active matrix
in the trace is bounded by `N·M`. -/
theorem ComplexPartialPivotGEPPUTrace_activeHistoryBound :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ}
      (htrace : ComplexPartialPivotGEPPUTrace n A U),
      ∀ (M : ℝ) (k N : ℕ), 0 ≤ M → 0 < k → k + n ≤ N + 1 →
        ComplexUpperHessenberg A →
        ComplexHessenbergStageBound M k A →
        ComplexGEPPActiveHistoryBound ((N : ℝ) * M) htrace := by
  intro n A U htrace
  induction htrace with
  | done =>
      intro M k N hM hk hdim hH hstage
      exact ComplexGEPPActiveHistoryBound.done
  | pivot hchoice hpivot hnext ih =>
      rename_i m A r U₁
      intro M k N hM hk hdim hH hstage
      refine ComplexGEPPActiveHistoryBound.pivot
        (C := (N : ℝ) * M) (hchoice := hchoice) (hpivot := hpivot)
        (hnext := hnext) ?_ ?_
      · intro i j
        by_cases hi : i.val = 0
        · have hrow := hstage.1 i j hi
          have hkN : k ≤ N := by omega
          have hkNR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          exact le_trans hrow (mul_le_mul_of_nonneg_right hkNR hM)
        · have htail := hstage.2 i j (by omega)
          have hN : 1 ≤ N := by omega
          have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          calc
            ‖A i j‖ ≤ M := htail
            _ = 1 * M := by ring
            _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right hNR hM
      · apply ih M (k + 1) N hM (by omega) (by omega)
        · exact complex_partialSchur_upperHessenberg hH hpivot
        · exact complex_partialSchur_stageBound
            hH hstage hchoice hpivot
  | skip hzero hnext ih =>
      rename_i m A U₁
      intro M k N hM hk hdim hH hstage
      refine ComplexGEPPActiveHistoryBound.skip
        (C := (N : ℝ) * M) (hzero := hzero) (hnext := hnext) ?_ ?_
      · intro i j
        by_cases hi : i.val = 0
        · have hrow := hstage.1 i j hi
          have hkN : k ≤ N := by omega
          have hkNR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          exact le_trans hrow (mul_le_mul_of_nonneg_right hkNR hM)
        · have htail := hstage.2 i j (by omega)
          have hN : 1 ≤ N := by omega
          have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          calc
            ‖A i j‖ ≤ M := htail
            _ = 1 * M := by ring
            _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right hNR hM
      · apply ih M (k + 1) N hM (by omega) (by omega)
        · exact complex_skip_upperHessenberg hH
        · exact complex_skip_stageBound hM hk hstage

/-- literal source growth history.** -/
theorem complex_hessenberg_GEPP_activeHistory_le_card {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ)
    (hH : ComplexUpperHessenberg A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    ComplexGEPPActiveHistoryBound
      ((n : ℝ) * complexMaxEntryNorm hn A) htrace := by
  exact ComplexPartialPivotGEPPUTrace_activeHistoryBound htrace
    (complexMaxEntryNorm hn A) 1 n
    (complexMaxEntryNorm_nonneg hn A) (by norm_num) (by omega)
    hH (complex_initialStageBound hn A)

/-- complex trace form.** Every entry exposed by
complex GEPP on an upper-Hessenberg matrix is bounded by `n max|A|`. -/
theorem complex_hessenberg_GEPP_entry_norm_le_card {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ)
    (hH : ComplexUpperHessenberg A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U)
    (i j : Fin n) :
    ‖U i j‖ ≤ (n : ℝ) * complexMaxEntryNorm hn A := by
  have hrow :=
    ComplexPartialPivotGEPPUTrace_entry_norm_le_hessenberg
      htrace (complexMaxEntryNorm hn A) 1
      (complexMaxEntryNorm_nonneg hn A) (by norm_num) hH
      (complex_initialStageBound hn A) i j
  have hcoef : ((1 + i.val : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hnat : 1 + i.val ≤ n := by omega
    exact_mod_cast hnat
  exact le_trans hrow
    (mul_le_mul_of_nonneg_right hcoef
      (complexMaxEntryNorm_nonneg hn A))

theorem complex_hessenberg_GEPP_growth_le_card {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hH : ComplexUpperHessenberg A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    complexGrowthFactor hn A U ≤ (n : ℝ) := by
  unfold complexGrowthFactor
  rw [div_le_iff₀ hAmax]
  apply complexMaxEntryNorm_le_of_entry_le_bound
  intro i j
  exact complex_hessenberg_GEPP_entry_norm_le_card
    hn A U hH htrace i j

/-- Source-facing existential form, valid also for singular nonzero complex
upper-Hessenberg matrices through the explicit zero-column-skip constructor. -/
theorem exists_complex_hessenberg_GEPP_growth_le_card {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℂ)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hH : ComplexUpperHessenberg A) :
    ∃ U : Fin n → Fin n → ℂ,
      ComplexPartialPivotGEPPUTrace n A U ∧
        (∀ i j : Fin n, j.val < i.val → U i j = 0) ∧
        complexGrowthFactor hn A U ≤ (n : ℝ) := by
  obtain ⟨U, htrace⟩ := exists_ComplexPartialPivotGEPPUTrace A
  exact ⟨U, htrace,
    ComplexPartialPivotGEPPUTrace_upper_zero htrace,
    complex_hessenberg_GEPP_growth_le_card
      hn A U hAmax hH htrace⟩

/-- Source-complete existential form of. Besides the actual
complex GEPP trace and its triangular output, it records the literal bound on
every active reduced matrix used in the definition of growth. -/
theorem exists_complex_hessenberg_GEPP_source_growth_le_card
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℂ)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hH : ComplexUpperHessenberg A) :
    ∃ U : Fin n → Fin n → ℂ,
      ∃ htrace : ComplexPartialPivotGEPPUTrace n A U,
        (∀ i j : Fin n, j.val < i.val → U i j = 0) ∧
        ComplexGEPPActiveHistoryBound
          ((n : ℝ) * complexMaxEntryNorm hn A) htrace ∧
        complexGrowthFactor hn A U ≤ (n : ℝ) := by
  obtain ⟨U, htrace⟩ := exists_ComplexPartialPivotGEPPUTrace A
  exact ⟨U, htrace,
    ComplexPartialPivotGEPPUTrace_upper_zero htrace,
    complex_hessenberg_GEPP_activeHistory_le_card
      hn A U hH htrace,
    complex_hessenberg_GEPP_growth_le_card
      hn A U hAmax hH htrace⟩

/-- Equal lower and upper bandwidth `p`, over the source field `ℂ`. -/
def ComplexIsBanded {n : ℕ} (p : ℕ)
    (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ i j : Fin n, j.val + p < i.val ∨ i.val + p < j.val → A i j = 0

/-- Complex-modulus version of Bohte's sharp active-window invariant.  The
scalar comparison function `luFactorBohteBaux` is the already-verified
closed recurrence from Bohte's proof. -/
def ComplexBandActiveBoundSharp (n p : ℕ) (M : ℝ)
    (S : Fin n → Fin n → ℂ) : Prop :=
  (∀ i j : Fin n, j.val + p < i.val → S i j = 0) ∧
  (∀ i j : Fin n, i.val ≤ p → 2 * p < j.val → S i j = 0) ∧
  (∀ i j : Fin n, i.val ≤ p →
    ‖S i j‖ ≤ M * luFactorBohteBaux p (2 * p - 1 - j.val) (i.val + 1)) ∧
  (∀ i i' j : Fin n, i.val ≤ p → i'.val ≤ p → j.val = 2 * p →
    S i j ≠ 0 → S i' j ≠ 0 → i = i') ∧
  (∀ i j : Fin n, p < i.val →
    ‖S i j‖ ≤ M ∧ (i.val + p < j.val → S i j = 0))

theorem complexBandActiveBoundSharp_of_isBanded {n p : ℕ}
    {M : ℝ} {A : Fin n → Fin n → ℂ} (hM : 0 ≤ M)
    (hband : ComplexIsBanded p A)
    (hbound : ∀ i j : Fin n, ‖A i j‖ ≤ M) :
    ComplexBandActiveBoundSharp n p M A := by
  have hMb : ∀ d i : ℕ, M ≤ M * luFactorBohteBaux p d i := fun d i =>
    le_mul_of_one_le_right hM (bohteBaux_one_le p d i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hband i j (Or.inl hij)
  · intro i j hi hj
    exact hband i j (Or.inr (by omega))
  · intro i j _hi
    exact le_trans (hbound i j) (hMb _ _)
  · intro i i' j hi hi' hj hne hne'
    have hiv : i.val = p := by
      by_contra h
      exact hne (hband i j (Or.inr (by omega)))
    have hiv' : i'.val = p := by
      by_contra h
      exact hne' (hband i' j (Or.inr (by omega)))
    exact Fin.ext (by omega)
  · intro i j hi
    exact ⟨hbound i j, fun hj => hband i j (Or.inr (by omega))⟩

theorem complexBandActiveSharp_entry_norm_le {n p : ℕ}
    {M : ℝ} {S : Fin n → Fin n → ℂ}
    (hM : 0 ≤ M)
    (hS : ComplexBandActiveBoundSharp n p M S)
    (i j : Fin n) :
    ‖S i j‖ ≤ luFactorBohteBaux p (2 * p - 1) 1 * M := by
  by_cases hi : i.val ≤ p
  · have h := hS.2.2.1 i j hi
    have htop := bohteBaux_le_top p (2 * p - 1)
      (2 * p - 1 - j.val) (i.val + 1) (by omega) (by omega)
    calc
      ‖S i j‖ ≤ M * luFactorBohteBaux p (2 * p - 1 - j.val)
          (i.val + 1) := h
      _ ≤ M * luFactorBohteBaux p (2 * p - 1) 1 :=
        mul_le_mul_of_nonneg_left htop hM
      _ = luFactorBohteBaux p (2 * p - 1) 1 * M := by ring
  · have h := (hS.2.2.2.2 i j (by omega)).1
    exact le_trans h
      (le_mul_of_one_le_left hM (bohteBaux_one_le p _ _))

/-- Signed real modulus envelope for one actual complex pivot.  The selected
pivot row is negated away from column zero.  Consequently its real Schur
update is the *sum* of the two modulus terms that bounds the complex Schur
update by the triangle inequality. -/
noncomputable def complexPivotEnvelope {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
  if i = r ∧ j ≠ 0 then -‖S i j‖ else ‖S i j‖

lemma complexPivotEnvelope_abs {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r i j : Fin (m + 1)) :
    |complexPivotEnvelope S r i j| = ‖S i j‖ := by
  by_cases h : i = r ∧ j ≠ 0 <;>
    simp [complexPivotEnvelope, h]

lemma complexPivotEnvelope_col_zero {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r i : Fin (m + 1)) :
    complexPivotEnvelope S r i 0 = ‖S i 0‖ := by
  simp [complexPivotEnvelope]

lemma complexPivotEnvelope_nonzero_iff {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r i j : Fin (m + 1)) :
    complexPivotEnvelope S r i j ≠ 0 ↔ S i j ≠ 0 := by
  rw [← abs_pos, complexPivotEnvelope_abs, norm_pos_iff]

lemma complexPivotEnvelope_partialPivotChoice {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1))
    (hchoice : complexPartialPivotChoice S r) :
    partialPivotChoice
      (complexPivotEnvelope S r) 0 r := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro i _hi
  simp only [complexPivotEnvelope_abs]
  exact hchoice i

lemma complexBandActive_to_realEnvelope {p m : ℕ} {M : ℝ}
    {S : Fin (m + 1) → Fin (m + 1) → ℂ} {r : Fin (m + 1)}
    (hS : ComplexBandActiveBoundSharp (m + 1) p M S) :
    BandActiveBoundSharp (m + 1) p M
      (complexPivotEnvelope S r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [complexPivotEnvelope, h1 i j hij]
  · intro i j hi hj
    simp [complexPivotEnvelope, h2 i j hi hj]
  · intro i j hi
    simpa [complexPivotEnvelope_abs] using h3 i j hi
  · intro i i' j hi hi' hj hne hne'
    apply h4 i i' j hi hi' hj
    · exact (complexPivotEnvelope_nonzero_iff S r i j).mp hne
    · exact (complexPivotEnvelope_nonzero_iff S r i' j).mp hne'
  · intro i j hi
    exact ⟨by simpa [complexPivotEnvelope_abs] using (h5 i j hi).1,
      fun hj => by simp [complexPivotEnvelope, (h5 i j hi).2 hj]⟩

/-- The signed-envelope Schur update pointwise majorizes the modulus of the
actual complex Schur update. -/
lemma complexPartialSchur_norm_le_realEnvelopeSchur {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1))
    (i j : Fin m) :
    ‖complexPartialSchur S r i j‖ ≤
      luFirstSchurComplement
        (rowPermutedMatrix
          (complexPivotEnvelope S r)
          (firstPivotRowSwap r)) i j := by
  let σ := firstPivotRowSwap r
  let x : ℂ := S (σ i.succ) j.succ
  let a : ℂ := S (σ i.succ) 0
  let b : ℂ := S r j.succ
  let p : ℂ := S r 0
  have hσ0 : σ (0 : Fin (m + 1)) = r := by
    simp [σ, firstPivotRowSwap]
  have hσr : σ r = 0 := by
    by_cases hr0 : r = 0
    · simp [σ, firstPivotRowSwap, hr0]
    · simp [σ, firstPivotRowSwap, hr0]
  have hσne : σ i.succ ≠ r := by
    intro h
    have hc := congrArg σ h
    rw [hσr] at hc
    have hinv := firstPivotRowSwap_involutive r i.succ
    change σ (σ i.succ) = i.succ at hinv
    rw [hinv] at hc
    exact Fin.succ_ne_zero i hc
  have hjs : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
  have hnormterm : ‖a * b / p‖ = ‖a‖ * ‖b‖ / ‖p‖ := by
    rw [norm_div, norm_mul]
  have htri : ‖x - a * b / p‖ ≤ ‖x‖ + ‖a‖ * ‖b‖ / ‖p‖ := by
    calc
      ‖x - a * b / p‖ ≤ ‖x‖ + ‖a * b / p‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖a‖ * ‖b‖ / ‖p‖ := by rw [hnormterm]
  have hreal :
      luFirstSchurComplement
          (rowPermutedMatrix
            (complexPivotEnvelope S r) σ) i j =
        ‖x‖ + ‖a‖ * ‖b‖ / ‖p‖ := by
    simp [luFirstSchurComplement, rowPermutedMatrix,
      complexPivotEnvelope, σ, hσ0, hσne, hjs,
      x, a, b, p]
    ring
  change ‖x - a * b / p‖ ≤ _
  rw [hreal]
  exact htri

lemma realEnvelopeSchur_nonneg {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℂ) (r : Fin (m + 1))
    (i j : Fin m) :
    0 ≤ luFirstSchurComplement
      (rowPermutedMatrix
        (complexPivotEnvelope S r)
        (firstPivotRowSwap r)) i j := by
  exact le_trans (norm_nonneg _)
    (complexPartialSchur_norm_le_realEnvelopeSchur
      S r i j)

/-- One actual complex partial-pivoting Schur step preserves Bohte's sharp
invariant.  The proof is a certified modulus-envelope bridge to the already
proved nonnegative scalar recurrence, not a real specialization of the input. -/
theorem complexBandActiveSharp_pivot_preserved {p m : ℕ}
    {S : Fin (m + 1) → Fin (m + 1) → ℂ} {M : ℝ}
    {r : Fin (m + 1)} (hM : 0 ≤ M)
    (hS : ComplexBandActiveBoundSharp (m + 1) p M S)
    (hchoice : complexPartialPivotChoice S r)
    (hpivot : S r 0 ≠ 0) :
    ComplexBandActiveBoundSharp m p M
      (complexPartialSchur S r) := by
  let R : Fin (m + 1) → Fin (m + 1) → ℝ :=
    complexPivotEnvelope S r
  let σ := firstPivotRowSwap r
  let Rnext : Fin m → Fin m → ℝ :=
    luFirstSchurComplement (rowPermutedMatrix R σ)
  have hR : BandActiveBoundSharp (m + 1) p M R := by
    simpa [R] using
      (complexBandActive_to_realEnvelope (r := r) hS)
  have hchoiceR : partialPivotChoice R 0 r := by
    simpa [R] using
      complexPivotEnvelope_partialPivotChoice S r hchoice
  have hpivotR : R r 0 ≠ 0 := by
    simp [R, complexPivotEnvelope_col_zero, hpivot]
  have hRnext : BandActiveBoundSharp m p M Rnext := by
    simpa [Rnext, R, σ] using
      bandActiveSharp_schur_preserved hM hR hchoiceR hpivotR
  have hdom : ∀ i j : Fin m, ‖complexPartialSchur S r i j‖ ≤ Rnext i j := by
    intro i j
    simpa [Rnext, R, σ] using
      complexPartialSchur_norm_le_realEnvelopeSchur
        S r i j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hz := hRnext.1 i j hij
    apply norm_eq_zero.mp
    apply le_antisymm
    · exact le_trans (hdom i j) (le_of_eq hz)
    · exact norm_nonneg _
  · intro i j hi hj
    have hz := hRnext.2.1 i j hi hj
    apply norm_eq_zero.mp
    apply le_antisymm
    · exact le_trans (hdom i j) (le_of_eq hz)
    · exact norm_nonneg _
  · intro i j hi
    exact le_trans (hdom i j) <| le_trans (le_abs_self (Rnext i j))
      (hRnext.2.2.1 i j hi)
  · intro i i' j hi hi' hj hne hne'
    apply hRnext.2.2.2.1 i i' j hi hi' hj
    · intro hz
      apply hne
      apply norm_eq_zero.mp
      apply le_antisymm
      · exact le_trans (hdom i j) (le_of_eq hz)
      · exact norm_nonneg _
    · intro hz
      apply hne'
      apply norm_eq_zero.mp
      apply le_antisymm
      · exact le_trans (hdom i' j) (le_of_eq hz)
      · exact norm_nonneg _
  · intro i j hi
    refine ⟨?_, ?_⟩
    · exact le_trans (hdom i j) <| le_trans (le_abs_self (Rnext i j))
        (hRnext.2.2.2.2 i j hi).1
    · intro hij
      have hz := (hRnext.2.2.2.2 i j hi).2 hij
      apply norm_eq_zero.mp
      apply le_antisymm
      · exact le_trans (hdom i j) (le_of_eq hz)
      · exact norm_nonneg _

/-- A singular zero-pivot-column skip also preserves Bohte's invariant.  The
active indices shift by one; inside the fill window the required comparison
is exactly one unfolding of Bohte's recurrence, while the entrant row uses the
unchanged source-band bound `M`. -/
theorem complexBandActiveSharp_skip_preserved {p m : ℕ}
    {S : Fin (m + 1) → Fin (m + 1) → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hS : ComplexBandActiveBoundSharp (m + 1) p M S) :
    ComplexBandActiveBoundSharp m p M
      (fun i j => S i.succ j.succ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hMb : ∀ d i : ℕ, M ≤ M * luFactorBohteBaux p d i := fun d i =>
    le_mul_of_one_le_right hM (bohteBaux_one_le p d i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply h1 i.succ j.succ
    simp only [Fin.val_succ]
    omega
  · intro i j hi hj
    by_cases hwin : i.succ.val ≤ p
    · exact h2 i.succ j.succ hwin (by simp only [Fin.val_succ]; omega)
    · have hbelow : p < i.succ.val := Nat.lt_of_not_ge hwin
      exact (h5 i.succ j.succ hbelow).2 (by simp only [Fin.val_succ]; omega)
  · intro i j hi
    by_cases hwin : i.succ.val ≤ p
    · have hsrc := h3 i.succ j.succ hwin
      by_cases hj : j.val < 2 * p - 1
      · let d := 2 * p - 2 - j.val
        have hdsrc : 2 * p - 1 - j.succ.val = d := by
          simp only [Fin.val_succ]
          dsimp [d]
          omega
        have hdtgt : 2 * p - 1 - j.val = d + 1 := by
          dsimp [d]
          omega
        have hrow : i.succ.val + 1 = i.val + 2 := by simp
        rw [hdsrc, hrow] at hsrc
        rw [hdtgt, bohteBaux_succ (by simpa using hwin)]
        calc
          ‖S i.succ j.succ‖
              ≤ M * luFactorBohteBaux p d (i.val + 2) := hsrc
          _ ≤ M * (luFactorBohteBaux p d (i.val + 2) +
                luFactorBohteBaux p d 1) := by
              apply mul_le_mul_of_nonneg_left _ hM
              exact le_add_of_nonneg_right (bohteBaux_nonneg p d 1)
      · have hdsrc : 2 * p - 1 - j.succ.val = 0 := by
          simp only [Fin.val_succ]
          omega
        have hdtgt : 2 * p - 1 - j.val = 0 := by omega
        rw [hdsrc] at hsrc
        rw [hdtgt]
        simpa [luFactorBohteBaux] using hsrc
    · have hbelow : p < i.succ.val := Nat.lt_of_not_ge hwin
      exact le_trans (h5 i.succ j.succ hbelow).1 (hMb _ _)
  · intro i i' j hi hi' hj hne hne'
    have hiv : i.val = p := by
      by_contra h
      have hwin : i.succ.val ≤ p := by
        simp only [Fin.val_succ]
        omega
      apply hne
      apply h2 i.succ j.succ hwin
      simp only [Fin.val_succ]
      omega
    have hiv' : i'.val = p := by
      by_contra h
      have hwin : i'.succ.val ≤ p := by
        simp only [Fin.val_succ]
        omega
      apply hne'
      apply h2 i'.succ j.succ hwin
      simp only [Fin.val_succ]
      omega
    exact Fin.ext (by omega)
  · intro i j hi
    have hbelow : p < i.succ.val := by simp only [Fin.val_succ]; omega
    refine ⟨(h5 i.succ j.succ hbelow).1, ?_⟩
    intro hij
    apply (h5 i.succ j.succ hbelow).2
    simp only [Fin.val_succ]
    omega

/-- Trace-level Bohte envelope for the actual complex executor, including
zero-column skips. -/
theorem ComplexPartialPivotGEPPUTrace_entry_norm_le_bohteAux :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ},
      ComplexPartialPivotGEPPUTrace n A U →
      ∀ (p : ℕ) (M : ℝ), 0 ≤ M →
        ComplexBandActiveBoundSharp n p M A →
        ∀ i j : Fin n,
          ‖U i j‖ ≤ luFactorBohteBaux p (2 * p - 1) 1 * M := by
  intro n A U htrace
  induction htrace with
  | done =>
      intro p M hM hA i
      exact Fin.elim0 i
  | pivot hchoice hpivot hnext ih =>
      rename_i m A r U₁
      intro p M hM hA i j
      by_cases hi : i = 0
      · subst i
        have hrow := complexBandActiveSharp_entry_norm_le
          hM hA r j
        simpa [complexLUFirstStepU, complexRowPermuted,
          firstPivotRowSwap] using hrow
      · by_cases hj : j = 0
        · subst j
          have hnonneg :
              0 ≤ luFactorBohteBaux p (2 * p - 1) 1 * M :=
            mul_nonneg (bohteBaux_nonneg p _ _) hM
          simpa [complexLUFirstStepU, hi] using hnonneg
        · have hnextInv := complexBandActiveSharp_pivot_preserved
            hM hA hchoice hpivot
          have hrec := ih p M hM hnextInv (i.pred hi) (j.pred hj)
          simpa [complexLUFirstStepU, hi, hj] using hrec
  | skip hzero hnext ih =>
      rename_i m A U₁
      intro p M hM hA i j
      by_cases hi : i = 0
      · subst i
        have hrow := complexBandActiveSharp_entry_norm_le
          hM hA 0 j
        simpa [complexLUFirstStepU] using hrow
      · by_cases hj : j = 0
        · subst j
          have hnonneg :
              0 ≤ luFactorBohteBaux p (2 * p - 1) 1 * M :=
            mul_nonneg (bohteBaux_nonneg p _ _) hM
          simpa [complexLUFirstStepU, hi] using hnonneg
        · have hnextInv :=
            complexBandActiveSharp_skip_preserved hM hA
          have hrec := ih p M hM hnextInv (i.pred hi) (j.pred hj)
          simpa [complexLUFirstStepU, hi, hj] using hrec

/-- Literal source-growth version of Bohte's recurrence: the same sharp
modulus envelope bounds every active reduced matrix in the complex GEPP
history, including histories containing singular zero-column skips. -/
theorem ComplexPartialPivotGEPPUTrace_activeHistoryBound_bohteAux :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℂ}
      (htrace : ComplexPartialPivotGEPPUTrace n A U),
      ∀ (p : ℕ) (M : ℝ), 0 ≤ M →
        ComplexBandActiveBoundSharp n p M A →
        ComplexGEPPActiveHistoryBound
          (luFactorBohteBaux p (2 * p - 1) 1 * M) htrace := by
  intro n A U htrace
  induction htrace with
  | done =>
      intro p M hM hA
      exact ComplexGEPPActiveHistoryBound.done
  | pivot hchoice hpivot hnext ih =>
      rename_i m A r U₁
      intro p M hM hA
      refine ComplexGEPPActiveHistoryBound.pivot
        (C := luFactorBohteBaux p (2 * p - 1) 1 * M)
        (hchoice := hchoice) (hpivot := hpivot) (hnext := hnext) ?_ ?_
      · intro i j
        exact complexBandActiveSharp_entry_norm_le hM hA i j
      · apply ih p M hM
        exact complexBandActiveSharp_pivot_preserved
          hM hA hchoice hpivot
  | skip hzero hnext ih =>
      rename_i m A U₁
      intro p M hM hA
      refine ComplexGEPPActiveHistoryBound.skip
        (C := luFactorBohteBaux p (2 * p - 1) 1 * M)
        (hzero := hzero) (hnext := hnext) ?_ ?_
      · intro i j
        exact complexBandActiveSharp_entry_norm_le hM hA i j
      · apply ih p M hM
        exact complexBandActiveSharp_skip_preserved hM hA

/-- literal complex source-growth history.** Every
active reduced matrix is bounded by the printed Bohte coefficient times the
largest entry of the input. -/
theorem complex_banded_GEPP_activeHistory_le_bohteBound {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ) (p : ℕ) (hp : 1 ≤ p)
    (hband : ComplexIsBanded p A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    ComplexGEPPActiveHistoryBound
      (luFactorBohteBound p * complexMaxEntryNorm hn A)
      htrace := by
  rw [← bohteBaux_top_eq_bohteBound hp]
  apply ComplexPartialPivotGEPPUTrace_activeHistoryBound_bohteAux
    htrace p (complexMaxEntryNorm hn A)
      (complexMaxEntryNorm_nonneg hn A)
  exact complexBandActiveBoundSharp_of_isBanded
    (complexMaxEntryNorm_nonneg hn A) hband
    (fun i j => entry_norm_le_complexMaxEntryNorm hn A i j)

/-- (Bohte), complex entry form.** -/
theorem complex_banded_GEPP_entry_norm_le_bohteBound {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ) (p : ℕ) (hp : 1 ≤ p)
    (hband : ComplexIsBanded p A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U)
    (i j : Fin n) :
    ‖U i j‖ ≤ luFactorBohteBound p *
      complexMaxEntryNorm hn A := by
  rw [← bohteBaux_top_eq_bohteBound hp]
  apply ComplexPartialPivotGEPPUTrace_entry_norm_le_bohteAux
    htrace p (complexMaxEntryNorm hn A)
      (complexMaxEntryNorm_nonneg hn A)
  exact complexBandActiveBoundSharp_of_isBanded
    (complexMaxEntryNorm_nonneg hn A) hband
    (fun i j => entry_norm_le_complexMaxEntryNorm hn A i j)

/-- (Bohte), complex growth-factor form.** This is
the printed `2^(2p-1) - (p-1)2^(p-2)` bound through the exact scalar
definition `luFactorBohteBound`. -/
theorem complex_banded_GEPP_growth_le_bohteBound {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ) (p : ℕ) (hp : 1 ≤ p)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hband : ComplexIsBanded p A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    complexGrowthFactor hn A U ≤ luFactorBohteBound p := by
  unfold complexGrowthFactor
  rw [div_le_iff₀ hAmax]
  apply complexMaxEntryNorm_le_of_entry_le_bound
  intro i j
  exact complex_banded_GEPP_entry_norm_le_bohteBound
    hn A U p hp hband htrace i j

/-- Source-facing existential complex executor for Bohte's theorem. -/
theorem exists_complex_banded_GEPP_growth_le_bohteBound {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℂ) (p : ℕ) (hp : 1 ≤ p)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hband : ComplexIsBanded p A) :
    ∃ U : Fin n → Fin n → ℂ,
      ComplexPartialPivotGEPPUTrace n A U ∧
        (∀ i j : Fin n, j.val < i.val → U i j = 0) ∧
        complexGrowthFactor hn A U ≤ luFactorBohteBound p := by
  obtain ⟨U, htrace⟩ := exists_ComplexPartialPivotGEPPUTrace A
  exact ⟨U, htrace,
    ComplexPartialPivotGEPPUTrace_upper_zero htrace,
    complex_banded_GEPP_growth_le_bohteBound
      hn A U p hp hAmax hband htrace⟩

/-- Source-complete existential form of the theorem: actual complex GEPP,
triangular output, the printed Bohte bound over the full reduced history, and
the corresponding final-output growth quotient. -/
theorem exists_complex_banded_GEPP_source_growth_le_bohteBound
    {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℂ)
    (p : ℕ) (hp : 1 ≤ p)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (hband : ComplexIsBanded p A) :
    ∃ U : Fin n → Fin n → ℂ,
      ∃ htrace : ComplexPartialPivotGEPPUTrace n A U,
        (∀ i j : Fin n, j.val < i.val → U i j = 0) ∧
        ComplexGEPPActiveHistoryBound
          (luFactorBohteBound p * complexMaxEntryNorm hn A)
          htrace ∧
        complexGrowthFactor hn A U ≤ luFactorBohteBound p := by
  obtain ⟨U, htrace⟩ := exists_ComplexPartialPivotGEPPUTrace A
  exact ⟨U, htrace,
    ComplexPartialPivotGEPPUTrace_upper_zero htrace,
    complex_banded_GEPP_activeHistory_le_bohteBound
      hn A U p hp hband htrace,
    complex_banded_GEPP_growth_le_bohteBound
      hn A U p hp hAmax hband htrace⟩

/-- The printed tridiagonal consequence over `ℂ`: common bandwidth one gives
complex GEPP growth at most two. -/
theorem complex_tridiagonal_GEPP_growth_le_two {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ)
    (hAmax : 0 < complexMaxEntryNorm hn A)
    (htri : ComplexIsBanded 1 A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    complexGrowthFactor hn A U ≤ 2 := by
  have h := complex_banded_GEPP_growth_le_bohteBound
    hn A U 1 (by norm_num) hAmax htri htrace
  rwa [bohteBound_tridiagonal] at h

/-- Literal source-history form of the printed tridiagonal consequence. -/
theorem complex_tridiagonal_GEPP_activeHistory_le_two {n : ℕ}
    (hn : 0 < n) (A U : Fin n → Fin n → ℂ)
    (htri : ComplexIsBanded 1 A)
    (htrace : ComplexPartialPivotGEPPUTrace n A U) :
    ComplexGEPPActiveHistoryBound
      (2 * complexMaxEntryNorm hn A) htrace := by
  have h := complex_banded_GEPP_activeHistory_le_bohteBound
    hn A U 1 (by norm_num) htri htrace
  rwa [bohteBound_tridiagonal] at h

noncomputable def luFactorRealMatrixToComplex {n : ℕ}
    (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℂ :=
  fun i j => (A i j : ℂ)

lemma realMatrixToComplex_norm {n : ℕ}
    (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    ‖luFactorRealMatrixToComplex A i j‖ = |A i j| := by
  simp [luFactorRealMatrixToComplex]

lemma realMatrixToComplex_maxEntryNorm {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    complexMaxEntryNorm hn (luFactorRealMatrixToComplex A) =
      maxEntryNorm hn A := by
  unfold complexMaxEntryNorm maxEntryNorm
  congr 1
  funext i
  congr 1
  funext j
  exact realMatrixToComplex_norm A i j

lemma realMatrixToComplex_partialChoice {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℝ) (r : Fin (m + 1))
    (hchoice : partialPivotChoice A 0 r) :
    complexPartialPivotChoice (luFactorRealMatrixToComplex A) r := by
  intro i
  simpa [realMatrixToComplex_norm] using hchoice.2 i (Nat.zero_le _)

lemma realMatrixToComplex_partialSchur {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    complexPartialSchur (luFactorRealMatrixToComplex A) r =
      luFactorRealMatrixToComplex
        (luFirstSchurComplement
          (rowPermutedMatrix A (firstPivotRowSwap r))) := by
  funext i j
  simp [complexPartialSchur, complexFirstSchurComplement,
    complexRowPermuted, luFactorRealMatrixToComplex,
    luFirstSchurComplement, rowPermutedMatrix]

lemma realMatrixToComplex_rowPermuted {n : ℕ}
    (A : Fin n → Fin n → ℝ) (σ : Fin n → Fin n) :
    complexRowPermuted (luFactorRealMatrixToComplex A) σ =
      luFactorRealMatrixToComplex (rowPermutedMatrix A σ) := by
  rfl

lemma realMatrixToComplex_luFirstStepU {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℝ)
    (U₁ : Fin m → Fin m → ℝ) :
    complexLUFirstStepU (luFactorRealMatrixToComplex A)
        (luFactorRealMatrixToComplex U₁) =
      luFactorRealMatrixToComplex (luFirstStepU A U₁) := by
  funext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [complexLUFirstStepU, luFirstStepU,
      luFactorRealMatrixToComplex, hi, hj]

/-- A real exact GEPP trace embeds as an exact complex GEPP trace, with all
pivot choices and Schur updates preserved. -/
theorem real_PartialPivotGEPPUTrace_to_complex :
    ∀ {n : ℕ} {A U : Fin n → Fin n → ℝ},
      PartialPivotGEPPUTrace n A U →
      ComplexPartialPivotGEPPUTrace n
        (luFactorRealMatrixToComplex A) (luFactorRealMatrixToComplex U) := by
  intro n A U htrace
  induction htrace with
  | done => exact ComplexPartialPivotGEPPUTrace.done
  | step hchoice hpivot hnext ih =>
      rename_i m A r U₁
      have hchoiceC := realMatrixToComplex_partialChoice A r hchoice
      have hpivotC : luFactorRealMatrixToComplex A r 0 ≠ 0 := by
        simpa [luFactorRealMatrixToComplex] using hpivot
      have hnextC :
          ComplexPartialPivotGEPPUTrace m
            (complexPartialSchur (luFactorRealMatrixToComplex A) r)
            (luFactorRealMatrixToComplex U₁) := by
        rw [realMatrixToComplex_partialSchur]
        exact ih
      have hstep := ComplexPartialPivotGEPPUTrace.pivot
        hchoiceC hpivotC hnextC
      rw [realMatrixToComplex_rowPermuted] at hstep
      rw [realMatrixToComplex_luFirstStepU] at hstep
      exact hstep

noncomputable def complexBohteExample : Fin 9 → Fin 9 → ℂ :=
  luFactorRealMatrixToComplex bohteExample

noncomputable def complexBohteExampleU : Fin 9 → Fin 9 → ℂ :=
  luFactorRealMatrixToComplex bohteExampleU

theorem complexBohteExample_trace :
    ComplexPartialPivotGEPPUTrace 9
      complexBohteExample complexBohteExampleU := by
  exact real_PartialPivotGEPPUTrace_to_complex
    bohteExample_trace_explicit

theorem complexBohteExample_isBanded :
    ComplexIsBanded 4 complexBohteExample := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    simp_all [complexBohteExample, luFactorRealMatrixToComplex,
      bohteExample]

lemma complexBohteExample_maxEntryNorm_pos :
    0 < complexMaxEntryNorm (by norm_num : 0 < 9)
      complexBohteExample := by
  have hentry := entry_norm_le_complexMaxEntryNorm
    (by norm_num : 0 < 9) complexBohteExample
      (0 : Fin 9) (0 : Fin 9)
  have hone : ‖complexBohteExample (0 : Fin 9) (0 : Fin 9)‖ = 1 := by
    norm_num [complexBohteExample, luFactorRealMatrixToComplex,
      bohteExample]
  rw [hone] at hentry
  linarith

lemma realMatrixToComplex_growth_eq {n : ℕ} (hn : 0 < n)
    (A U : Fin n → Fin n → ℝ)
    (hA : 0 < maxEntryNorm hn A) :
    complexGrowthFactor hn (luFactorRealMatrixToComplex A)
        (luFactorRealMatrixToComplex U) =
      growthFactorEntry hn A U hA := by
  unfold complexGrowthFactor growthFactorEntry
  rw [realMatrixToComplex_maxEntryNorm,
    realMatrixToComplex_maxEntryNorm]

/-- complex near-attainability.** the displayed
`n = 9 = 2·4+1` matrix is a genuine complex bandwidth-four input whose exact
complex GEPP trace has growth at least `bohteBound 4 - 1`. -/
theorem complex_bohte_near_attainability :
    (9 : ℕ) = 2 * 4 + 1 ∧
    ComplexIsBanded 4 complexBohteExample ∧
    ComplexPartialPivotGEPPUTrace 9
      complexBohteExample complexBohteExampleU ∧
    luFactorBohteBound 4 - 1 ≤
      complexGrowthFactor (by norm_num : 0 < 9)
        complexBohteExample complexBohteExampleU := by
  have hrealPos :
      0 < maxEntryNorm (by norm_num : 0 < 9) bohteExample := by
    simpa [complexBohteExample,
      realMatrixToComplex_maxEntryNorm] using
        complexBohteExample_maxEntryNorm_pos
  have hnear := bohte_example_growth_ge_bohteBound_sub_one
    (by norm_num : 0 < 9) hrealPos
  have hgrowth := realMatrixToComplex_growth_eq
    (by norm_num : 0 < 9) bohteExample
      bohteExampleU hrealPos
  refine ⟨by norm_num, complexBohteExample_isBanded,
    complexBohteExample_trace, ?_⟩
  simpa [complexBohteExample,
    complexBohteExampleU, hgrowth] using hnear

end NumStability

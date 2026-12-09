import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds

/-!
# NormwiseDiscrepancy LiteralSource

Canonical destination for material split out of
`NumStability.Algorithms.Cholesky_Source` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace NumStability

/-- The condition number occurring in the display. -/
noncomputable def sourceKappa2 {n : ℕ}
    (A Ainv : Fin n → Fin n → ℝ) : ℝ :=
  opNorm2 A * opNorm2 Ainv

/-- The printed relative perturbation for a supplied `p`-norm value of `A`.
The numerator is Frobenius for both `p = 2` and `p = F`. -/
noncomputable def sourceEpsilon {n : ℕ}
    (A_p : ℝ) (DeltaA : Fin n → Fin n → ℝ) : ℝ :=
  frobNorm DeltaA / A_p

/-- The literal rational right-hand side of the normwise
estimate. -/
noncomputable def sourceNormwiseRHS (kappa epsilon : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * (kappa * epsilon) /
    (1 - kappa * epsilon)

/-- The SPD diagonal matrix `diag(1, 1/4)` used in the literal-source
counterexample.  Its condition number is four. -/
def counterA : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then if i.val = 0 then 1 else 1 / 4 else 0

/-- The exact Cholesky factor `diag(1, 1/2)`. -/
def counterR : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then if i.val = 0 then 1 else 1 / 2 else 0

/-- The exact inverse `diag(1, 4)`. -/
def counterAinv : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then if i.val = 0 then 1 else 4 else 0

/-- The symmetric perturbation `diag(1/2, 0)`.  It satisfies
`||A^-1 DeltaA||_2 = 1/2 < 1`, while
`kappa_2(A) * ||DeltaA||_2 / ||A||_2 = 2 > 1`. -/
def counterDeltaA : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j ∧ i.val = 0 then 1 / 2 else 0

/-- The perturbed matrix `A + DeltaA`, kept in literal source form. -/
def counterAplus : Fin 2 → Fin 2 → ℝ :=
  fun i j => counterA i j + counterDeltaA i j

/-- The (unique) positive-diagonal Cholesky factor of the perturbed matrix. -/
def counterRhat : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then
    if i.val = 0 then Real.sqrt (3 / 2 : ℝ) else 1 / 2
  else 0

theorem counterA_isSymPosDef :
    IsSymPosDef 2 counterA := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [counterA]
  · intro x hx
    obtain ⟨i, hi⟩ := hx
    have hcoords : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    simp only [Fin.sum_univ_two, counterA]
    rcases hcoords with h0 | h1
    · have hs0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have hs1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
      norm_num
      nlinarith
    · have hs0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
      have hs1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      norm_num
      nlinarith

theorem counterR_cholesky :
    CholeskyFactSpec 2 counterA counterR := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hji
    have hij : i ≠ j := by
      intro h
      subst j
      omega
    simp [counterR, hij]
  · intro i
    fin_cases i <;> norm_num [counterR]
  · intro i j
    fin_cases i <;> fin_cases j
    · norm_num [Fin.sum_univ_two, counterR,
        counterA]
    · simp [counterR,
        counterA]
    · simp [counterR,
        counterA]
    · norm_num [Fin.sum_univ_two, counterR,
        counterA]

theorem counterDeltaA_symmetric :
    ∀ i j : Fin 2,
      counterDeltaA i j = counterDeltaA j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [counterDeltaA]

theorem counterAplus_eq :
    counterAplus =
      fun i j : Fin 2 =>
        if i = j then if i.val = 0 then (3 / 2 : ℝ) else 1 / 4 else 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [counterAplus, counterA,
      counterDeltaA]

theorem counterRhat_cholesky :
    CholeskyFactSpec 2 counterAplus counterRhat := by
  have hsqrt : 0 < Real.sqrt (3 / 2 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hsquare : Real.sqrt (3 / 2 : ℝ) * Real.sqrt (3 / 2 : ℝ) =
      3 / 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hji
    have hij : i ≠ j := by
      intro h
      subst j
      omega
    simp [counterRhat, hij]
  · intro i
    fin_cases i <;> norm_num [counterRhat, hsqrt]
  · intro i j
    rw [counterAplus_eq]
    fin_cases i <;> fin_cases j
    · simpa [Fin.sum_univ_two, counterRhat] using hsquare
    · simp [counterRhat]
    · simp [counterRhat]
    · norm_num [Fin.sum_univ_two, counterRhat]

theorem counterA_inverse :
    IsLeftInverse 2 counterA counterAinv ∧
      IsRightInverse 2 counterA counterAinv := by
  constructor <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [matMul, Fin.sum_univ_two, counterA,
        counterAinv, idMatrix] <;> rfl

theorem counterA_opNorm2 :
    opNorm2 counterA = 1 := by
  unfold opNorm2
  rw [show counterA =
      Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else 1 / 4) by
        ext i j
        simp [counterA, Matrix.diagonal_apply]]
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup
      (fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 1 / 4‖₊) = 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _hi
      fin_cases i
      · norm_num
      · norm_num
        exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
    · simpa using Finset.le_sup
        (s := Finset.univ)
        (f := fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 1 / 4‖₊)
        (Finset.mem_univ (0 : Fin 2))
  rw [hsup]
  norm_num

theorem counterR_opNorm2 :
    opNorm2 counterR = 1 := by
  unfold opNorm2
  rw [show counterR =
      Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else 1 / 2) by
        ext i j
        simp [counterR, Matrix.diagonal_apply]]
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup
      (fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 1 / 2‖₊) = 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _hi
      fin_cases i
      · norm_num
      · norm_num
        exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
    · simpa using Finset.le_sup
        (s := Finset.univ)
        (f := fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 1 / 2‖₊)
        (Finset.mem_univ (0 : Fin 2))
  rw [hsup]
  norm_num

theorem counterAinv_opNorm2 :
    opNorm2 counterAinv = 4 := by
  unfold opNorm2
  rw [show counterAinv =
      Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else 4) by
        ext i j
        simp [counterAinv, Matrix.diagonal_apply]]
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup
      (fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 4‖₊) = 4 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _hi
      fin_cases i
      · norm_num
        change (1 : ℝ) ≤ 4
        norm_num
      · norm_num
    · simpa using Finset.le_sup
        (s := Finset.univ)
        (f := fun i : Fin 2 => ‖if i.val = 0 then (1 : ℝ) else 4‖₊)
        (Finset.mem_univ (1 : Fin 2))
  rw [hsup]
  norm_num

theorem counter_product :
    matMul 2 counterAinv counterDeltaA =
      counterDeltaA := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matMul, Fin.sum_univ_two, counterAinv,
      counterDeltaA]
  rfl

theorem counterDeltaA_opNorm2 :
    opNorm2 counterDeltaA = 1 / 2 := by
  unfold opNorm2
  rw [show counterDeltaA =
      Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then (1 / 2 : ℝ) else 0) by
        ext i j
        simp [counterDeltaA, Matrix.diagonal_apply]
        aesop]
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup
      (fun i : Fin 2 => ‖if i.val = 0 then (1 / 2 : ℝ) else 0‖₊) =
        (1 / 2 : NNReal) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _hi
      fin_cases i
      · norm_num
      · norm_num
        exact (zero_le (1 / 2 : NNReal))
    · have h := Finset.le_sup
        (s := Finset.univ)
        (f := fun i : Fin 2 => ‖if i.val = 0 then (1 / 2 : ℝ) else 0‖₊)
        (Finset.mem_univ (0 : Fin 2))
      norm_num at h ⊢
      exact h
  rw [hsup]
  norm_num

theorem counterDeltaA_frobNormSq :
    frobNormSq counterDeltaA = 1 / 4 := by
  unfold frobNormSq counterDeltaA
  norm_num [Fin.sum_univ_two]

theorem counterDeltaA_frobNorm :
    frobNorm counterDeltaA = 1 / 2 := by
  have hsq := counterDeltaA_frobNormSq
  have hnonneg := frobNorm_nonneg counterDeltaA
  rw [← frobNorm_sq] at hsq
  nlinarith

/-- The counterexample satisfies the literal smallness hypothesis printed in
-/
theorem counter_sourceSmallness :
    opNorm2
        (matMul 2 counterAinv counterDeltaA) < 1 := by
  rw [counter_product, counterDeltaA_opNorm2]
  norm_num

theorem counter_sourceKappa2 :
    sourceKappa2 counterA
      counterAinv = 4 := by
  simp [sourceKappa2, counterA_opNorm2,
    counterAinv_opNorm2]

theorem counter_sourceEpsilon :
    sourceEpsilon (opNorm2 counterA)
        counterDeltaA = 1 / 2 := by
  simp [sourceEpsilon, counterDeltaA_frobNorm,
    counterA_opNorm2]

theorem counter_kappa_mul_epsilon_gt_one :
    1 < sourceKappa2 counterA
        counterAinv *
      sourceEpsilon
        (opNorm2 counterA)
        counterDeltaA := by
  rw [counter_sourceKappa2, counter_sourceEpsilon]
  norm_num

theorem counter_sourceNormwiseRHS_neg :
    sourceNormwiseRHS
        (sourceKappa2 counterA
          counterAinv)
        (sourceEpsilon
          (opNorm2 counterA)
          counterDeltaA) < 0 := by
  rw [counter_sourceKappa2, counter_sourceEpsilon]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold sourceNormwiseRHS
  have hnum : 0 < (1 / Real.sqrt 2) * ((4 : ℝ) * (1 / 2)) := by
    positivity
  have hden : 1 - (4 : ℝ) * (1 / 2) < 0 := by norm_num
  exact div_neg_of_pos_of_neg hnum hden

/-- **Source discrepancy for the normwise display.**

For the literal `p = 2` data above, no perturbation can satisfy the printed
rational inequality: its left side is nonnegative while its right side is
strictly negative. -/
theorem printed_normwise_p2_source_discrepancy :
    ¬ ∃ DeltaR : Fin 2 → Fin 2 → ℝ,
      frobNorm DeltaR / opNorm2 counterR ≤
        sourceNormwiseRHS
          (sourceKappa2 counterA
            counterAinv)
          (sourceEpsilon
            (opNorm2 counterA)
            counterDeltaA) := by
  rintro ⟨DeltaR, hbound⟩
  have hlhs : 0 ≤ frobNorm DeltaR / opNorm2 counterR := by
    simpa [counterR_opNorm2] using frobNorm_nonneg DeltaR
  have hrhs := counter_sourceNormwiseRHS_neg
  linarith

/-- Literal conclusion-shaped version of the source discrepancy: adding the
actual Cholesky-factor requirement cannot rescue the impossible printed
inequality. -/
theorem printed_normwise_p2_factor_source_discrepancy :
    ¬ ∃ DeltaR : Fin 2 → Fin 2 → ℝ,
      CholeskyFactSpec 2 counterAplus
        (fun i j => counterR i j + DeltaR i j) ∧
      frobNorm DeltaR / opNorm2 counterR ≤
        sourceNormwiseRHS
          (sourceKappa2 counterA
            counterAinv)
          (sourceEpsilon
            (opNorm2 counterA)
            counterDeltaA) := by
  rintro ⟨DeltaR, _hfactor, hbound⟩
  exact printed_normwise_p2_source_discrepancy
    ⟨DeltaR, hbound⟩

/-- The corrected rational display has a positive denominator exactly on its
mathematically meaningful domain. -/
theorem sourceNormwiseRHS_nonneg_of_domain
    {kappa epsilon : ℝ} (hkappa : 0 ≤ kappa) (hepsilon : 0 ≤ epsilon)
    (hsmall : kappa * epsilon < 1) :
    0 ≤ sourceNormwiseRHS kappa epsilon := by
  unfold sourceNormwiseRHS
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hden : 0 < 1 - kappa * epsilon := sub_pos.mpr hsmall
  positivity

/-- Conversely, a nonzero relative factor perturbation cannot satisfy the
printed rational inequality unless the omitted domain condition holds.  Thus
`kappa * epsilon < 1` is logically necessary for the displayed estimate, not
just a convenient proof side condition. -/
theorem sourceNormwise_domain_necessary
    {kappa epsilon lhs : ℝ}
    (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) (hlhs : 0 < lhs)
    (hbound : lhs ≤ sourceNormwiseRHS kappa epsilon) :
    kappa * epsilon < 1 := by
  by_contra hnot
  have hge : 1 ≤ kappa * epsilon := not_lt.mp hnot
  by_cases heq : kappa * epsilon = 1
  · have hrhs : sourceNormwiseRHS kappa epsilon = 0 := by
      simp [sourceNormwiseRHS, heq]
    rw [hrhs] at hbound
    linarith
  · have hgt : 1 < kappa * epsilon := lt_of_le_of_ne hge (Ne.symm heq)
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hnum : 0 < (1 / Real.sqrt 2) * (kappa * epsilon) := by
      positivity
    have hden : 1 - kappa * epsilon < 0 := by linarith
    have hrhs : sourceNormwiseRHS kappa epsilon < 0 := by
      exact div_neg_of_pos_of_neg hnum hden
    linarith

end NumStability

end

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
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
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.SchurComplement

/-!
# CompletePivotedPSD ActualRun

Canonical destination for material split out of
`NumStability.Algorithms.PivotedPSDSourceClosure` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/-- The computed stage matrix of the factor-form complete-pivoting executor. -/
noncomputable def choleskyCpState (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (t : ℕ) : Fin n → Fin n → ℝ :=
  fl_cpStateFactor fp hn A t

/-- The diagonal pivot actually selected by the computed trace. -/
noncomputable def CpPivotValue (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (t : ℕ) : ℝ :=
  choleskyCpState fp hn A t (fl_cpPivotFactor fp hn A t)
    (fl_cpPivotFactor fp hn A t)

/-- A stage passes the complete-pivoting stopping test when its selected
largest computed diagonal does not exceed `tol`. -/
def cpStopsAt (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (tol : ℝ) (t : ℕ) : Prop :=
  CpPivotValue fp hn A t ≤ tol

/-- The computed row emitted at stage `t`.  It contains the rounded square
root at the pivot and rounded divisions away from it. -/
noncomputable def cpRow (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  fl_cpRowOf fp (choleskyCpState fp hn A t)
    (fl_cpPivotFactor fp hn A t)

/-- Gram matrix of the first `r` rows emitted by the actual executor. -/
noncomputable def cpGram (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (r : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => ∑ t ∈ Finset.range r,
    cpRow fp hn A t i * cpRow fp hn A t j

/-- The all-orders backward error in the exact identity
`Gram + trailing = A + E`. -/
noncomputable def CpBackwardError (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ) :
    Fin n → Fin n → ℝ :=
  fun i j => cpGram fp hn A r i j +
    choleskyCpState fp hn A r i j - A i j

/-- Residual of the truncated computed factor itself. -/
noncomputable def CpFactorResidual (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ) :
    Fin n → Fin n → ℝ :=
  fun i j => cpGram fp hn A r i j - A i j

/-- Concrete output of `r` stages of complete-pivoted PSD Cholesky. -/
structure CompletePivotedPSDOutput (n : ℕ) where
  stages : ℕ
  pivot : ℕ → Fin n
  row : ℕ → Fin n → ℝ
  gram : Fin n → Fin n → ℝ
  trailing : Fin n → Fin n → ℝ
  backwardError : Fin n → Fin n → ℝ

/-- The actual fixed-stage executor used in. -/
noncomputable def CompletePivotedPSDExecutor (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ) :
    CompletePivotedPSDOutput n where
  stages := r
  pivot := fl_cpPivotFactor fp hn A
  row := cpRow fp hn A
  gram := cpGram fp hn A r
  trailing := choleskyCpState fp hn A r
  backwardError := CpBackwardError fp hn A r

/-- The executor's stored matrices satisfy the displayed backward equation
definitionally, with no factorization certificate supplied by the caller. -/
theorem completePivotedPSD_executor_backward_equation
    (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (r : ℕ) (i j : Fin n) :
    let out := CompletePivotedPSDExecutor fp hn A r
    out.gram i j + out.trailing i j = A i j + out.backwardError i j := by
  dsimp [CompletePivotedPSDExecutor, CpBackwardError]
  ring

/-- Search the bounded run for the first stage whose selected diagonal passes
the stopping tolerance.  `none` means that no stage `t ≤ n` passed. -/
noncomputable def cpFirstStop? (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (tol : ℝ) : Option ℕ := by
  classical
  exact if h : ∃ t : ℕ, t ≤ n ∧ cpStopsAt fp hn A tol t then
    some (Nat.find h)
  else none

/-- The bounded search returns a genuine first stopping stage. -/
theorem cpFirstStop?_spec (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (tol : ℝ)
    (hex : ∃ t : ℕ, t ≤ n ∧ cpStopsAt fp hn A tol t) :
    ∃ r : ℕ,
      cpFirstStop? fp hn A tol = some r ∧
      r ≤ n ∧ cpStopsAt fp hn A tol r ∧
      ∀ s : ℕ, s < r → ¬ cpStopsAt fp hn A tol s := by
  classical
  let r := Nat.find hex
  have hrspec := Nat.find_spec hex
  refine ⟨r, ?_, hrspec.1, hrspec.2, ?_⟩
  · simp [cpFirstStop?, hex, r]
  · intro s hsr hsstop
    exact Nat.find_min hex hsr ⟨le_trans (Nat.le_of_lt hsr) hrspec.1, hsstop⟩

/-- Complete pivoting turns the scalar selected-pivot test into a test on
every computed diagonal entry. -/
theorem CpStopsAt_all_diag (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (tol : ℝ) (r : ℕ)
    (hstop : cpStopsAt fp hn A tol r) :
    ∀ i : Fin n, choleskyCpState fp hn A r i i ≤ tol := by
  intro i
  exact le_trans
    (diagArgmax_max hn (choleskyCpState fp hn A r) i) hstop

/-- The explicit one-stage rounding contribution in the factor-form trace. -/
noncomputable def CpRoundUnit (fp : FPModel) (δ ρ c : ℝ) : ℝ :=
  fp.u * ((c + δ / 2) + (c + δ / 2) ^ 2 / (ρ / 2)) +
    (1 + fp.u) * gamma fp 5 * ((c + δ / 2) ^ 2 / (ρ / 2))

/-- Growth factor for propagating one-stage state error. -/
noncomputable def cpGrowth (_δ ρ c : ℝ) : ℝ :=
  1 + (3 * c ^ 2 + c) / (ρ / 2) ^ 2

/-- Explicit accumulated state-error budget. -/
noncomputable def cpBudget (fp : FPModel) (δ ρ c : ℝ)
    (t : ℕ) : ℝ :=
  CpRoundUnit fp δ ρ c * t * cpGrowth δ ρ c ^ t

/-- The single scalar smallness guard makes the explicit budget admissible for
the pivot-agreement and backward-error inductions. -/
theorem CpBudget_properties (fp : FPModel) (r : ℕ) (δ ρ c : ℝ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4)) :
    cpBudget fp δ ρ c 0 = 0 ∧
    (∀ t : ℕ, t < r →
      cpBudget fp δ ρ c t +
          (3 * c ^ 2 * cpBudget fp δ ρ c t +
            c * cpBudget fp δ ρ c t ^ 2) / (ρ / 2) ^ 2 +
          CpRoundUnit fp δ ρ c ≤
        cpBudget fp δ ρ c (t + 1)) ∧
    (∀ t : ℕ, t < r → cpBudget fp δ ρ c t < δ / 2) ∧
    (∀ t : ℕ, t < r → cpBudget fp δ ρ c t ≤ ρ / 4) := by
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le hδ hδρ
  have hγ5 : 0 ≤ gamma fp 5 := gamma_nonneg fp h5
  let U : ℝ := CpRoundUnit fp δ ρ c
  let K : ℝ := cpGrowth δ ρ c
  let g : ℕ → ℝ := fun t => U * t * K ^ t
  have hU0 : 0 ≤ U := by
    dsimp [U, CpRoundUnit]
    have hcd : (0 : ℝ) ≤ c + δ / 2 := by linarith
    have hq : (0 : ℝ) ≤ (c + δ / 2) ^ 2 / (ρ / 2) := by
      exact div_nonneg (sq_nonneg _) (by linarith)
    exact add_nonneg
      (mul_nonneg fp.u_nonneg (add_nonneg hcd hq))
      (mul_nonneg (mul_nonneg (by linarith [fp.u_nonneg]) hγ5) hq)
  have hK1 : (1 : ℝ) ≤ K := by
    dsimp [K, cpGrowth]
    have : (0 : ℝ) ≤ (3 * c ^ 2 + c) / (ρ / 2) ^ 2 := by
      positivity
    linarith
  have hgle : ∀ t : ℕ, t ≤ r → g t ≤ g r := by
    intro t htr
    dsimp [g]
    have htr' : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    have hpow : K ^ t ≤ K ^ r := pow_le_pow_right₀ hK1 htr
    calc
      U * (t : ℝ) * K ^ t ≤ U * (r : ℝ) * K ^ t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htr' hU0) (by positivity)
      _ ≤ U * (r : ℝ) * K ^ r := by
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg hU0 (Nat.cast_nonneg r))
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : ∀ t : ℕ, 0 ≤ g t := by
    intro t
    dsimp [g]
    positivity
  have hsmallg : g r < min (min 1 (δ / 2)) (ρ / 4) := by
    simpa [g, U, K, cpBudget] using hsmall
  have hg1 : ∀ t : ℕ, t < r → g t ≤ 1 := by
    intro t htr
    exact le_trans (hgle t (Nat.le_of_lt htr))
      (le_of_lt (lt_of_lt_of_le hsmallg
        (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hghalf : ∀ t : ℕ, t < r → g t < δ / 2 := by
    intro t htr
    exact lt_of_le_of_lt (hgle t (Nat.le_of_lt htr))
      (lt_of_lt_of_le hsmallg
        (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hgt4 : ∀ t : ℕ, t < r → g t ≤ ρ / 4 := by
    intro t htr
    exact le_trans (hgle t (Nat.le_of_lt htr))
      (le_of_lt (lt_of_lt_of_le hsmallg (min_le_right _ _)))
  have hgstep : ∀ t : ℕ, t < r →
      g t + (3 * c ^ 2 * g t + c * g t ^ 2) / (ρ / 2) ^ 2 + U ≤
        g (t + 1) := by
    intro t htr
    have hgt0 := hg_nonneg t
    have hgt1 := hg1 t htr
    have habs : 3 * c ^ 2 * g t + c * g t ^ 2 ≤
        (3 * c ^ 2 + c) * g t := by
      nlinarith [mul_nonneg (mul_nonneg hc hgt0)
        (sub_nonneg.mpr hgt1)]
    have hKrec : g t * K + U ≤ g (t + 1) := by
      dsimp [g]
      push_cast
      have hpow : (1 : ℝ) ≤ K ^ (t + 1) := one_le_pow₀ hK1
      have heq : U * (t : ℝ) * K ^ t * K =
          U * (t : ℝ) * K ^ (t + 1) := by
        rw [pow_succ]
        ring
      nlinarith [heq, mul_nonneg hU0 (sub_nonneg.mpr hpow)]
    have hexp : g t + (3 * c ^ 2 + c) * g t / (ρ / 2) ^ 2 =
        g t * K := by
      dsimp [K, cpGrowth]
      field_simp
    have hdiv : (3 * c ^ 2 * g t + c * g t ^ 2) / (ρ / 2) ^ 2 ≤
        (3 * c ^ 2 + c) * g t / (ρ / 2) ^ 2 := by
      gcongr
    calc
      g t + (3 * c ^ 2 * g t + c * g t ^ 2) / (ρ / 2) ^ 2 + U
          ≤ g t + (3 * c ^ 2 + c) * g t / (ρ / 2) ^ 2 + U := by
            linarith [hdiv]
      _ = g t * K + U := by rw [hexp]
      _ ≤ g (t + 1) := hKrec
  have hgbudget : ∀ t : ℕ, g t = cpBudget fp δ ρ c t := by
    intro t
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [← hgbudget 0] using hg0
  · intro t htr
    simpa [← hgbudget t, ← hgbudget (t + 1), U] using hgstep t htr
  · intro t htr
    simpa [← hgbudget t] using hghalf t htr
  · intro t htr
    simpa [← hgbudget t] using hgt4 t htr

/-- A uniform entry bound gives the dimension-costing operator-2-norm bound
used in displays. -/
theorem opNorm2Le_of_uniform_abs (n : ℕ) (M : Fin n → Fin n → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hM : ∀ i j : Fin n, |M i j| ≤ b) :
    opNorm2Le M (b * n) := by
  have hones := onesMatrix_opNorm2Le n
  have hscaled := opNorm2Le_smul n (fun _ _ : Fin n => (1 : ℝ)) n b hb hones
  have hdom : ∀ i j : Fin n, |M i j| ≤ b * (1 : ℝ) := by
    intro i j
    simpa using hM i j
  simpa [mul_comm] using
    (opNorm2Le_of_abs_le n M (fun _ _ : Fin n => b * (1 : ℝ))
      hdom (b * n) hscaled)

/-- Explicit all-orders componentwise error constant for the actual factor
rows. -/
noncomputable def CpGramErrorBound (fp : FPModel) (r : ℕ)
    (δ c : ℝ) : ℝ :=
  (r : ℝ) * (fp.u * (c + δ / 2) + (2 * fp.u + fp.u ^ 2) *
    (2 * (1 + fp.u) ^ 2 / (1 - fp.u) ^ 2 *
      Real.sqrt (c + δ / 2)) ^ 2)

/-- The single smallness guard gives exact/computed state proximity at every
stage, including the stopping stage. -/
theorem CpState_close_of_smallness (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ)
    (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4)) :
    (∀ i j : Fin n,
      |cpState hn A r i j - choleskyCpState fp hn A r i j| ≤
        cpBudget fp δ ρ c r) ∧
    (∀ s : ℕ, s < r →
      cpPivot hn A s = fl_cpPivotFactor fp hn A s) := by
  simpa [choleskyCpState, cpBudget, CpRoundUnit,
    cpGrowth] using
    (fl_cpPivotFactor_sequence_agrees_small fp hn A r δ ρ c hδ hδρ hc
      h5 hgap hfloor hcap (by
        simpa [cpBudget, CpRoundUnit, cpGrowth]
          using hsmall) r le_rfl)

/-- Combined actual-run certificate for and displays
. -/
structure CpActualCertificate (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (r : ℕ) (δ ρ c tol : ℝ) : Prop where
  stages_le : r ≤ n
  backwardEquation : ∀ i j : Fin n,
    cpGram fp hn A r i j + choleskyCpState fp hn A r i j =
      A i j + CpBackwardError fp hn A r i j
  backwardError_componentwise : ∀ i j : Fin n,
    |CpBackwardError fp hn A r i j| ≤
      CpGramErrorBound fp r δ c
  backwardError_normwise :
    opNorm2Le (CpBackwardError fp hn A r)
      (CpGramErrorBound fp r δ c * n)
  exactTrailing_componentwise : ∀ i j : Fin n,
    |cpState hn A r i j| ≤ tol + cpBudget fp δ ρ c r
  computedTrailing_componentwise : ∀ i j : Fin n,
    |choleskyCpState fp hn A r i j| ≤
      tol + 2 * cpBudget fp δ ρ c r
  computedTrailing_normwise :
    opNorm2Le (choleskyCpState fp hn A r)
      ((tol + 2 * cpBudget fp δ ρ c r) * n)
  factorResidual_componentwise : ∀ i j : Fin n,
    |CpFactorResidual fp hn A r i j| ≤
      CpGramErrorBound fp r δ c + tol +
        2 * cpBudget fp δ ρ c r
  factorResidual_normwise :
    opNorm2Le (CpFactorResidual fp hn A r)
      ((CpGramErrorBound fp r δ c + tol +
        2 * cpBudget fp δ ρ c r) * n)

/-- Reading a successful bounded search result exposes both the stopping stage
and its minimality. -/
theorem cpFirstStop?_eq_some (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (tol : ℝ) (r : ℕ)
    (hfirst : cpFirstStop? fp hn A tol = some r) :
    r ≤ n ∧ cpStopsAt fp hn A tol r ∧
      ∀ s : ℕ, s < r → ¬ cpStopsAt fp hn A tol s := by
  classical
  by_cases hex : ∃ t : ℕ, t ≤ n ∧ cpStopsAt fp hn A tol t
  · rw [cpFirstStop?, dite_eq_left hex] at hfirst
    injection hfirst with hr
    subst r
    have hspec := Nat.find_spec hex
    refine ⟨hspec.1, hspec.2, ?_⟩
    intro s hs hsst
    exact Nat.find_min hex hs
      ⟨le_trans (Nat.le_of_lt hs) hspec.1, hsst⟩
  · rw [cpFirstStop?, dite_eq_right hex] at hfirst
    simp at hfirst

/-- actual numerical-rank decision.** If the bounded
executor's first zero-tolerance stop is `r`, the stage-`r` selected pivot is
nonpositive, every computed diagonal is nonpositive, and every earlier
selected pivot was positive. -/
theorem actual_first_nonpositive (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ)
    (hfirst : cpFirstStop? fp hn A 0 = some r) :
    nonpositivePivotCriterion
        (choleskyCpState fp hn A r) r ∧
      (∀ s : ℕ, s < r → 0 < CpPivotValue fp hn A s) := by
  obtain ⟨_, hstop, hminimal⟩ :=
    cpFirstStop?_eq_some fp hn A 0 r hfirst
  have hall := CpStopsAt_all_diag fp hn A 0 r hstop
  constructor
  · intro i _
    exact hall i
  · intro s hs
    have hnstop := hminimal s hs
    simp only [cpStopsAt, not_le] at hnstop
    exact hnstop

/-- actual numerical-rank decision.** The returned rank
is the first stage whose largest computed diagonal is at most the stated
fraction of the initial computed pivot. -/
theorem actual_first_relativeDiagonal (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (ε : ℝ) (r : ℕ)
    (hfirst : cpFirstStop? fp hn A
      (ε * CpPivotValue fp hn A 0) = some r) :
    relativeDiagonalStopCriterion
        (choleskyCpState fp hn A r) r ε
          (CpPivotValue fp hn A 0) ∧
      (∀ s : ℕ, s < r →
        ε * CpPivotValue fp hn A 0 <
          CpPivotValue fp hn A s) := by
  obtain ⟨_, hstop, hminimal⟩ := cpFirstStop?_eq_some fp hn A
    (ε * CpPivotValue fp hn A 0) r hfirst
  have hall := CpStopsAt_all_diag fp hn A
    (ε * CpPivotValue fp hn A 0) r hstop
  constructor
  · intro i _
    exact hall i
  · intro s hs
    have hnstop := hminimal s hs
    simp only [cpStopsAt, not_le] at hnstop
    exact hnstop

end NumStability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.Cholesky.CholeskyDemmel
import ComputationalMathematics.Algorithms.Cholesky.CholeskyFl
import ComputationalMathematics.Algorithms.Cholesky.CholeskyNonsym
import ComputationalMathematics.Algorithms.Cholesky.CholeskySpec
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.ErrorAnalysis.Certificates
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Perturbation.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.ScaledStage
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralExtrema.Basic
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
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
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.AbsoluteFactorBounds.AbsoluteFactorNorm.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.Mathias.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Complex.ComplexPositiveDefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PivotSequenceStability.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PivotSequenceStability.SourceClosure
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.CompletePivotingBound
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.Basic
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.EntryBounds.Results
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.UnpivotedGrowth.Basic
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.LeadingMinorsCounterexample.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Exact.Factorization.Basic
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ErrorAnalysis.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Existence
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.SchurComplement
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Termination
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.WNormBound
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.RoundedCholesky.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.Success.FailureVacuity.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ComponentwisePerturbation.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.NormwiseDiscrepancy.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.ActualRun
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.PsdErrorAnalysis
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.RoundedErrorAnalysis.Bounds

/-!
# ErrorBounds

Canonical destination for 6 declaration(s) relocated from
`NumStability.Algorithms.PivotedPSDSourceClosure` during wave R04. Declaration names, kinds, signatures and
visibilities are unchanged; authored-private declarations keep their
names and change only their mangled module owner, per the reviewed
B0008 private-normalization map.
-/

/-!
# PivotedPSDSourceClosure (compatibility module)

Historical path, retained so existing imports of `NumStability.Algorithms.PivotedPSDSourceClosure`
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

open scoped BigOperators

namespace NumStability

/-- Displays, stopping form: a scalar test on the actual
selected computed pivot controls the exact PSD Schur residual, the computed
trailing state, and the latter's operator 2-norm. -/
theorem actual_trailing_from_stop (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (hPSD : IsPosSemiDef n A)
    (r : ℕ) (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4))
    (tol : ℝ) (htol : 0 ≤ tol)
    (hstop : cpStopsAt fp hn A tol r) :
    (∀ i j : Fin n, |cpState hn A r i j| ≤
      tol + cpBudget fp δ ρ c r) ∧
    (∀ i j : Fin n, |choleskyCpState fp hn A r i j| ≤
      tol + 2 * cpBudget fp δ ρ c r) ∧
    opNorm2Le (choleskyCpState fp hn A r)
      ((tol + 2 * cpBudget fp δ ρ c r) * n) := by
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le hδ hδρ
  obtain ⟨hclose, _⟩ := CpState_close_of_smallness fp hn A r
    δ ρ c hδ hδρ hc h5 hgap hfloor hcap hsmall
  have hSr : IsPosSemiDef n (cpState hn A r) :=
    cpState_isPosSemiDef hn A hPSD r fun s hs =>
      lt_of_lt_of_le hρ0 (hfloor s hs)
  have hcomputedDiag := CpStopsAt_all_diag fp hn A tol r hstop
  have hexactDiag : ∀ i : Fin n,
      cpState hn A r i i ≤ tol + cpBudget fp δ ρ c r := by
    intro i
    have hab := abs_le.mp (hclose i i)
    linarith [hcomputedDiag i, hab.2]
  have hexact : ∀ i j : Fin n, |cpState hn A r i j| ≤
      tol + cpBudget fp δ ρ c r :=
    psd_abs_entry_le_maxdiag (cpState hn A r) hSr
      (tol + cpBudget fp δ ρ c r) hexactDiag
  have hcomputed : ∀ i j : Fin n, |choleskyCpState fp hn A r i j| ≤
      tol + 2 * cpBudget fp δ ρ c r := by
    intro i j
    have htri : |choleskyCpState fp hn A r i j| ≤
        |cpState hn A r i j| +
          |cpState hn A r i j - choleskyCpState fp hn A r i j| := by
      calc
        |choleskyCpState fp hn A r i j| =
            |cpState hn A r i j +
              (choleskyCpState fp hn A r i j - cpState hn A r i j)| := by
                congr 1
                ring
        _ ≤ |cpState hn A r i j| +
            |choleskyCpState fp hn A r i j - cpState hn A r i j| :=
              abs_add_le _ _
        _ = |cpState hn A r i j| +
            |cpState hn A r i j - choleskyCpState fp hn A r i j| := by
              rw [abs_sub_comm]
    linarith [htri, hexact i j, hclose i j]
  let i0 : Fin n := ⟨0, hn⟩
  have hg0 : 0 ≤ cpBudget fp δ ρ c r :=
    le_trans (abs_nonneg _) (hclose i0 i0)
  have hb0 : 0 ≤ tol + 2 * cpBudget fp δ ρ c r := by
    linarith
  exact ⟨hexact, hcomputed,
    opNorm2Le_of_uniform_abs n (choleskyCpState fp hn A r)
      (tol + 2 * cpBudget fp δ ρ c r) hb0 hcomputed⟩

/--  / displays, actual-run componentwise
closure under one explicit smallness guard.  The error matrix is the one
computed from the executor, not a caller-supplied certificate. -/
theorem actual_componentwise (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ)
    (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5) (hu8 : fp.u ≤ 1 / 8)
    (hmul : ∀ x y : ℝ, fp.fl_mul x y = fp.fl_mul y x)
    (hPSD : IsPosSemiDef n A)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4)) :
    ∀ i j : Fin n, |CpBackwardError fp hn A r i j| ≤
      CpGramErrorBound fp r δ c := by
  obtain ⟨hg0, hgstep, hghalf, hgt4⟩ :=
    CpBudget_properties fp r δ ρ c hδ hδρ hc h5 hsmall
  intro i j
  simpa [CpBackwardError, cpGram,
    cpRow, choleskyCpState, CpGramErrorBound,
    CpRoundUnit] using
    (as_run_backward_error fp hn A r δ ρ c hδ hδρ hc
      h5 hu8 hmul hPSD (cpBudget fp δ ρ c) hg0
      (by simpa [CpRoundUnit] using hgstep) hghalf hgt4
      hgap hfloor hcap i j)

/-- Normwise consequence for the actual all-orders backward error. -/
theorem actual_backwardError_opNorm2 (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (r : ℕ)
    (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5) (hu8 : fp.u ≤ 1 / 8)
    (hmul : ∀ x y : ℝ, fp.fl_mul x y = fp.fl_mul y x)
    (hPSD : IsPosSemiDef n A)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4)) :
    opNorm2Le (CpBackwardError fp hn A r)
      (CpGramErrorBound fp r δ c * n) := by
  have hE := actual_componentwise fp hn A r δ ρ c
    hδ hδρ hc h5 hu8 hmul hPSD hgap hfloor hcap hsmall
  have hcd : (0 : ℝ) ≤ c + δ / 2 := by linarith
  have hB0 : 0 ≤ CpGramErrorBound fp r δ c := by
    dsimp [CpGramErrorBound]
    have hu0 := fp.u_nonneg
    have hcoef : (0 : ℝ) ≤ 2 * fp.u + fp.u ^ 2 := by
      nlinarith [fp.u_nonneg, sq_nonneg fp.u]
    exact mul_nonneg (Nat.cast_nonneg r)
      (add_nonneg (mul_nonneg hu0 hcd)
        (mul_nonneg hcoef (sq_nonneg _)))
  exact opNorm2Le_of_uniform_abs n (CpBackwardError fp hn A r)
    (CpGramErrorBound fp r δ c) hB0 hE

/-- actual complete-pivoted PSD source closure.**

The factor rows, trailing matrix, and error are constructed by the executor.
Under the no-tie stage data and the explicit scalar smallness guard, a scalar
computed pivot stop yields the componentwise and operator-norm forms of
, together with the norm of the truncated-factor residual. -/
theorem completePivotedPSD_actual_source_closed
    (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (r : ℕ) (hrn : r ≤ n)
    (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5) (hu8 : fp.u ≤ 1 / 8)
    (hmul : ∀ x y : ℝ, fp.fl_mul x y = fp.fl_mul y x)
    (hPSD : IsPosSemiDef n A)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4))
    (tol : ℝ) (htol : 0 ≤ tol)
    (hstop : cpStopsAt fp hn A tol r) :
    CpActualCertificate fp hn A r δ ρ c tol := by
  have hE := actual_componentwise fp hn A r δ ρ c
    hδ hδρ hc h5 hu8 hmul hPSD hgap hfloor hcap hsmall
  have hEnorm := actual_backwardError_opNorm2 fp hn A r δ ρ c
    hδ hδρ hc h5 hu8 hmul hPSD hgap hfloor hcap hsmall
  obtain ⟨hexact, htrail, htrailNorm⟩ :=
    actual_trailing_from_stop fp hn A hPSD r δ ρ c
      hδ hδρ hc h5 hgap hfloor hcap hsmall tol htol hstop
  have hres : ∀ i j : Fin n,
      |CpFactorResidual fp hn A r i j| ≤
        CpGramErrorBound fp r δ c + tol +
          2 * cpBudget fp δ ρ c r := by
    intro i j
    have heq : CpFactorResidual fp hn A r i j =
        CpBackwardError fp hn A r i j -
          choleskyCpState fp hn A r i j := by
      simp only [CpFactorResidual, CpBackwardError]
      ring
    rw [heq]
    have htri : |CpBackwardError fp hn A r i j -
        choleskyCpState fp hn A r i j| ≤
        |CpBackwardError fp hn A r i j| +
          |choleskyCpState fp hn A r i j| := by
      have h := abs_add_le (CpBackwardError fp hn A r i j)
        (-choleskyCpState fp hn A r i j)
      simpa [sub_eq_add_neg] using h
    linarith [htri, hE i j, htrail i j]
  have hcd : (0 : ℝ) ≤ c + δ / 2 := by linarith
  have hB0 : 0 ≤ CpGramErrorBound fp r δ c := by
    dsimp [CpGramErrorBound]
    have hcoef : (0 : ℝ) ≤ 2 * fp.u + fp.u ^ 2 := by
      nlinarith [fp.u_nonneg, sq_nonneg fp.u]
    exact mul_nonneg (Nat.cast_nonneg r)
      (add_nonneg (mul_nonneg fp.u_nonneg hcd)
        (mul_nonneg hcoef (sq_nonneg _)))
  let i0 : Fin n := ⟨0, hn⟩
  have hg0 : 0 ≤ cpBudget fp δ ρ c r := by
    have hclose := (CpState_close_of_smallness fp hn A r δ ρ c
      hδ hδρ hc h5 hgap hfloor hcap hsmall).1 i0 i0
    exact le_trans (abs_nonneg _) hclose
  have hresB0 : 0 ≤ CpGramErrorBound fp r δ c + tol +
      2 * cpBudget fp δ ρ c r := by linarith
  have hresNorm := opNorm2Le_of_uniform_abs n
    (CpFactorResidual fp hn A r)
    (CpGramErrorBound fp r δ c + tol +
      2 * cpBudget fp δ ρ c r) hresB0 hres
  refine ⟨hrn, ?_, hE, hEnorm, hexact, htrail, htrailNorm, hres, hresNorm⟩
  intro i j
  simp only [CpBackwardError]
  ring

/-- **--, actual residual guarantee.** A relative
diagonal stop on the computed executor implies the printed residual-norm
criterion with the explicit dimension cost and the honest accumulated-state
term. -/
theorem actualCompletePivotedCholesky_residualNorm_bound
    (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (hPSD : IsPosSemiDef n A)
    (r : ℕ) (δ ρ c : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hc : 0 ≤ c)
    (h5 : gammaValid fp 5)
    (hgap : ∀ t : ℕ, t < r → ∀ i : Fin n, i ≠ cpPivot hn A t →
      cpState hn A t i i + δ ≤
        cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hfloor : ∀ t : ℕ, t < r →
      ρ ≤ cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hcap : ∀ t : ℕ, t < r → ∀ i j : Fin n,
      |cpState hn A t i j| ≤ c)
    (hsmall : cpBudget fp δ ρ c r <
      min (min 1 (δ / 2)) (ρ / 4))
    (ε : ℝ) (hε : 0 ≤ ε) (hAop : 0 < opNorm2 A)
    (hstop : cpStopsAt fp hn A
      (ε * CpPivotValue fp hn A 0) r) :
    residualStopCriterion
      (opNorm2 (choleskyCpState fp hn A r)) (opNorm2 A)
      ((n : ℝ) * ε +
        2 * (n : ℝ) * cpBudget fp δ ρ c r / opNorm2 A) := by
  have hp0 : 0 ≤ CpPivotValue fp hn A 0 := by
    dsimp [CpPivotValue, choleskyCpState, fl_cpStateFactor]
    exact isPosSemiDef_diag_nonneg A hPSD _
  have hp0le : CpPivotValue fp hn A 0 ≤ opNorm2 A := by
    dsimp [CpPivotValue, choleskyCpState, fl_cpStateFactor]
    exact diag_le_opNorm2Le A (opNorm2 A) (opNorm2Le_opNorm2 A) _
  obtain ⟨_, _, htrailNorm⟩ := actual_trailing_from_stop
    fp hn A hPSD r δ ρ c hδ hδρ hc h5 hgap hfloor hcap hsmall
      (ε * CpPivotValue fp hn A 0) (mul_nonneg hε hp0) hstop
  let i0 : Fin n := ⟨0, hn⟩
  have hclose := (CpState_close_of_smallness fp hn A r δ ρ c
    hδ hδρ hc h5 hgap hfloor hcap hsmall).1 i0 i0
  have hg0 : 0 ≤ cpBudget fp δ ρ c r :=
    le_trans (abs_nonneg _) hclose
  have hbound0 : 0 ≤
      (ε * CpPivotValue fp hn A 0 +
        2 * cpBudget fp δ ρ c r) * n := by positivity
  have hnorm := opNorm2_le_of_opNorm2Le
    (choleskyCpState fp hn A r) hbound0 htrailNorm
  have hmono :
      (ε * CpPivotValue fp hn A 0 +
          2 * cpBudget fp δ ρ c r) * n ≤
        (ε * opNorm2 A + 2 * cpBudget fp δ ρ c r) * n := by
    gcongr
  have heq :
      ((n : ℝ) * ε +
          2 * (n : ℝ) * cpBudget fp δ ρ c r / opNorm2 A) *
          opNorm2 A =
        (ε * opNorm2 A + 2 * cpBudget fp δ ρ c r) * n := by
    field_simp
  unfold residualStopCriterion
  rw [heq]
  exact hnorm.trans hmono

/-- Source-shaped no-ties wrapper: the auxiliary gap, pivot floor, and entry
cap are constructed from finiteness.  Thus the only quantitative premise left
for a concrete run is the displayed scalar smallness guard on the constructed
budget. -/
theorem completePivotedPSD_actual_of_noTies
    (fp : FPModel) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (r : ℕ) (hrn : r ≤ n)
    (hpivot : ∀ t : ℕ, t < r →
      0 < cpState hn A t (cpPivot hn A t) (cpPivot hn A t))
    (hnoTies : NoTies hn A r)
    (h5 : gammaValid fp 5) (hu8 : fp.u ≤ 1 / 8)
    (hmul : ∀ x y : ℝ, fp.fl_mul x y = fp.fl_mul y x)
    (hPSD : IsPosSemiDef n A) :
    ∃ δ ρ c : ℝ,
      0 < δ ∧ δ ≤ ρ ∧ 0 ≤ c ∧
      ∀ (_hsmall : cpBudget fp δ ρ c r <
          min (min 1 (δ / 2)) (ρ / 4))
        (tol : ℝ), 0 ≤ tol → cpStopsAt fp hn A tol r →
          CpActualCertificate fp hn A r δ ρ c tol := by
  obtain ⟨δ, ρ, c, hδ, hδρ, hc, hgap, hfloor, hcap⟩ :=
    finite_noTies_gap_floor_cap hn A r hpivot hnoTies
  refine ⟨δ, ρ, c, hδ, hδρ, hc, ?_⟩
  intro hsmall tol htol hstop
  exact completePivotedPSD_actual_source_closed fp hn A r hrn
    δ ρ c hδ hδρ hc h5 hu8 hmul hPSD hgap hfloor hcap hsmall
      tol htol hstop

end NumStability

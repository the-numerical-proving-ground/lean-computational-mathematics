import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.MatrixPowers.ComputedIteration.Model
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.RealDiagonal
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.ResolventPowerBounds.ComputedIteration

/-!
# Real Cases

W06 semantic leaf. Whole declaration commands are copied from the frozen C0005 owners; local private notations are expanded at their use sites.
-/

-- Algorithms/MatrixPowers.lean
--
--  Error analysis of matrix powers.
--
-- Covers (finite precision bounds for computed A^m via repeated
-- matrix-vector products) and the similarity-based convergence engine
-- underlying (Higham–Knight).













namespace NumStability

open scoped BigOperators

-- ============================================================
--   Backward error model for computed matrix powers
-- ============================================================


























-- ============================================================
--   Concrete floating-point realization –
-- ============================================================






































-- ============================================================
-- One-step componentwise bound
-- ============================================================
























-- ============================================================
--   Componentwise forward bound (consequence of 18.10–18.11)
-- ============================================================















































-- ============================================================
--   Normwise forward bound
-- ============================================================






































-- ============================================================
--   Sufficient convergence condition (normwise,
-- ============================================================





















-- ============================================================
--   Matrix-level componentwise bound (column by column)
-- ============================================================


























-- ============================================================
--   Nonneg matrix specialization
-- ============================================================















-- ============================================================
--   Similarity-based convergence engine (
-- ============================================================











































































-- ============================================================
--   Corollary: normwise bound via similarity
-- ============================================================


























































-- ============================================================
-- JordanFormSpec and convergence condition
-- ============================================================
















































/-- **Conditional reduction of ** (Higham–Knight).

    This is **not** a full proof of. It *assumes* the
    perturbation-absorbing similarity construction via
    `JordanFormSpec.similarity_absorbs` (an undischarged axiom — see there) and
    then performs only the statement elementary telescoping step. The source row
    for remains OPEN until that axiom is discharged.

    Given Jordan form data (X, X⁻¹, ρ, t) with ρ(A) < 1 and the Higham–Knight
    condition

      4t · c · κ∞(X) · ‖A‖∞ < (1 − ρ(A))^t

    where t = max_i n_i (largest Jordan block), c is the per-step backward
    error bound, and κ∞(X) = ‖X‖∞ · ‖X⁻¹‖∞, it concludes geometric decay:
    ∃ C q, q < 1 ∧ ‖v_m‖∞ ≤ C · q^m · ‖v_0‖∞, with C = κ∞(S) for the scaled
    similarity S = X P(ε) (; in general κ∞(S) ≥ κ∞(X) when t > 1.

    Compose with `computedMatPow_tendsto_zero_of_geometric` to obtain the
    limit fl(A^m) → 0. -/
theorem realMatrixPowers_convergence_criterion (n : ℕ) (hn : 0 < n)
    (A X X_inv : Fin n → Fin n → ℝ)
    (hJ : JordanFormSpec n hn A X X_inv)
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hCond : 4 * hJ.max_block_size * c *
      (infNorm X * infNorm X_inv) * infNorm A <
      (1 - hJ.spectral_radius) ^ hJ.max_block_size) :
    ∃ (C q : ℝ), 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ m, infNormVec (v m) ≤
        C * q ^ m * infNormVec (v 0) := by
  obtain ⟨S, S_inv, q, hSr, hq0, hq1, hAbsorb⟩ :=
    hJ.similarity_absorbs c hc hCond
  exact ⟨infNorm S * infNorm S_inv, q,
    mul_nonneg (infNorm_nonneg S) (infNorm_nonneg S_inv),
    hq0, hq1, fun m =>
    similarity_normwise_bound n hn A S S_inv hSr v c hComp q hq0 hAbsorb m⟩

-- ============================================================
--   Limit form of the convergence conclusion
-- ============================================================
























-- ============================================================
--   End-to-end conditional forms with the limit conclusion
-- ============================================================

/-- **End-to-end conditional form of the theorem for the actual
    floating-point iteration.**  Composes the concrete
    realization (`fl_matPowVecSeq`, per-step constant `γ_{n+2}`), the
    conditional reduction `realMatrixPowers_convergence_criterion`, and the limit wrapper: under
    the Jordan-data hypothesis (including the ASSUMED `similarity_absorbs`
    construction — see `JordanFormSpec`) and the Higham–Knight condition
    The stated relation with the printed constant `γ_{n+2}`, the computed vectors
    satisfy `‖fl(Aᵐ v₀)‖∞ → 0`.

    Still conditional on the `similarity_absorbs` axiom; the
    source row remains OPEN until that construction is discharged. -/
theorem realRoundedMatrixPowers_tendsto_zero (fp : FPModel) (n : ℕ) (hn : 0 < n)
    (A X X_inv : Fin n → Fin n → ℝ)
    (hJ : JordanFormSpec n hn A X X_inv)
    (v0 : Fin n → ℝ) (hval : gammaValid fp (n + 2))
    (hCond : 4 * hJ.max_block_size * gamma fp (n + 2) *
      (infNorm X * infNorm X_inv) * infNorm A <
      (1 - hJ.spectral_radius) ^ hJ.max_block_size) :
    Filter.Tendsto
      (fun m => infNormVec (fl_matPowVecSeq fp n A v0 m))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, q, hC, hq0, hq1, hbound⟩ :=
    realMatrixPowers_convergence_criterion n hn A X X_inv hJ
      (fl_matPowVecSeq fp n A v0) (gamma fp (n + 2))
      (gamma_nonneg fp hval)
      (computedMatPowVec_fl_matVec_gamma_add_two fp n A v0 hval)
      hCond
  exact computedMatPow_tendsto_zero_of_geometric n
    (fl_matPowVecSeq fp n A v0) C q hq0 hq1 hbound

/-- **Conditional reduction of ** (Higham–Knight), algebraic
    `t = 1` form. the statement proof of reduces the
    pseudospectral hypothesis to with `t = 1` (diagonalizable
    `A`), where condition becomes
    `4 · c · κ∞(X) · ‖A‖∞ < 1 − ρ(A)`.  This theorem formalizes exactly
    that reduction target with the limit conclusion `‖v_m‖∞ → 0`.

    NOT the full: the pseudospectral packaging
    (`ρ_ε(A) < 1` with `ε = cₙu‖A‖₂`, –, the unique dominant
    eigenvalue and norm normalizations, and the O(ε²) proviso) is deferred —
    pseudospectra are absent from Mathlib and this repository.  Also
    conditional on the `similarity_absorbs` axiom via `realMatrixPowers_convergence_criterion`;
    the source row remains OPEN. -/
theorem diagonalizableMatrixPowers_perturbation_criterion (n : ℕ) (hn : 0 < n)
    (A X X_inv : Fin n → Fin n → ℝ)
    (hJ : JordanFormSpec n hn A X X_inv)
    (ht : hJ.max_block_size = 1)
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hCond : 4 * c * (infNorm X * infNorm X_inv) * infNorm A <
      1 - hJ.spectral_radius) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) := by
  have hCond1 : 4 * hJ.max_block_size * c *
      (infNorm X * infNorm X_inv) * infNorm A <
      (1 - hJ.spectral_radius) ^ hJ.max_block_size := by
    rw [ht]
    simpa using hCond
  obtain ⟨C, q, hC, hq0, hq1, hbound⟩ :=
    realMatrixPowers_convergence_criterion n hn A X X_inv hJ v c hc hComp hCond1
  exact computedMatPow_tendsto_zero_of_geometric n v C q hq0 hq1 hbound

-- ============================================================
--   Discharging `similarity_absorbs`: real-diagonalizable case (t = 1)
-- ============================================================






















































































































/-- **Axiom-free real-diagonalizable case of ** (limit form,
    abstract error model): if `X⁻¹AX = J` is diagonal with `|J i i| ≤ ρ < 1`
    and the `t = 1` Higham–Knight condition `4·c·κ∞(X)·‖A‖∞ < 1 − ρ` holds,
    then any computed-power sequence with per-step budget `c` satisfies
    `‖v_m‖∞ → 0`.  No `similarity_absorbs` assumption: the construction is
    discharged by `JordanFormSpec.ofRealDiagonal`. -/
theorem real_diagonalizable_tendsto (n : ℕ) (hn : 0 < n)
    (A X X_inv J : Fin n → Fin n → ℝ)
    (hXr : IsRightInverse n X X_inv)
    (hsim : matMul n X_inv (matMul n A X) = J)
    (hdiag : ∀ i j, i ≠ j → J i j = 0)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam : ∀ i, |J i i| ≤ ρ)
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hCond : 4 * c * (infNorm X * infNorm X_inv) * infNorm A < 1 - ρ) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) :=
  diagonalizableMatrixPowers_perturbation_criterion n hn A X X_inv
    (JordanFormSpec.ofRealDiagonal n hn A X X_inv J hXr hsim hdiag ρ hρ0 hρ1 hlam)
    rfl v c hc hComp hCond

/-- **Axiom-free real-diagonalizable case of the theorem for the actual
    floating-point iteration**: with `X⁻¹AX = J` diagonal, `|J i i| ≤ ρ < 1`,
    and `4·γ_{n+2}·κ∞(X)·‖A‖∞ < 1 − ρ`, the computed vectors
    `fl(Aᵐ v₀)` (repeated `fl_matVec`) satisfy `‖fl(Aᵐ v₀)‖∞ → 0`.
    Fully end-to-end: concrete algorithm, concrete rounding model,
    no assumed construction. -/
theorem real_diagonalizable_fl_tendsto (fp : FPModel)
    (n : ℕ) (hn : 0 < n)
    (A X X_inv J : Fin n → Fin n → ℝ)
    (hXr : IsRightInverse n X X_inv)
    (hsim : matMul n X_inv (matMul n A X) = J)
    (hdiag : ∀ i j, i ≠ j → J i j = 0)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam : ∀ i, |J i i| ≤ ρ)
    (v0 : Fin n → ℝ) (hval : gammaValid fp (n + 2))
    (hCond : 4 * gamma fp (n + 2) * (infNorm X * infNorm X_inv) *
      infNorm A < 1 - ρ) :
    Filter.Tendsto
      (fun m => infNormVec (fl_matPowVecSeq fp n A v0 m))
      Filter.atTop (nhds 0) :=
  real_diagonalizable_tendsto n hn A X X_inv J hXr hsim hdiag
    ρ hρ0 hρ1 hlam (fl_matPowVecSeq fp n A v0) (gamma fp (n + 2))
    (gamma_nonneg fp hval)
    (computedMatPowVec_fl_matVec_gamma_add_two fp n A v0 hval) hCond

-- ============================================================
--   Exact arithmetic:, real-diagonalizable case
-- ============================================================












































































































































































-- ============================================================
--   : weighted (Collatz–Wielandt) certificate form
-- ============================================================





































































































































end NumStability

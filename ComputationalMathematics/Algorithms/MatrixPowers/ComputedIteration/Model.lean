import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model

/-!
# Algorithms.MatrixPowers.ComputedIteration.Model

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

/-- Model for computing A^m v by repeated matrix-vector multiplication.

    At each step the computed vector satisfies
      v_{k+1} = (A + ΔA_k) · v_k,   |ΔA_k| ≤ c · |A|  componentwise
    corresponding to –.

    The constant c is `gamma fp n` when each step is a standard matVec
    of an n-column matrix (from `matVec_backward_error`). -/
structure ComputedMatPowVec (n : ℕ) (A : Fin n → Fin n → ℝ)
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) : Prop where
  step : ∀ k, ∃ ΔA : Fin n → Fin n → ℝ,
    (∀ i j, |ΔA i j| ≤ c * |A i j|) ∧
    (∀ i, v (k + 1) i = ∑ j : Fin n, (A i j + ΔA i j) * v k j)

/-- Weakening the per-step perturbation constant: a computed-power sequence
    with componentwise budget `c` also satisfies any larger budget `c'`. -/
theorem ComputedMatPowVec.mono {n : ℕ} {A : Fin n → Fin n → ℝ}
    {v : ℕ → (Fin n → ℝ)} {c c' : ℝ} (hcc : c ≤ c')
    (h : ComputedMatPowVec n A v c) : ComputedMatPowVec n A v c' := by
  constructor
  intro k
  obtain ⟨ΔA, hΔ, heq⟩ := h.step k
  exact ⟨ΔA, fun i j =>
    (hΔ i j).trans (mul_le_mul_of_nonneg_right hcc (abs_nonneg _)), heq⟩

-- ============================================================
--   Concrete floating-point realization –
-- ============================================================

/-- The computed iteration `v_{k+1} = fl(A · v_k)` by repeated floating-point
    matrix–vector products, starting from `v0`.  This is the concrete
    algorithm whose error recurrence is. -/
noncomputable def fl_matPowVecSeq (fp : FPModel) (n : ℕ)
    (A : Fin n → Fin n → ℝ) (v0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => v0
  | k + 1 => fl_matVec fp n n A (fl_matPowVecSeq fp n A v0 k)

/-- **Concrete realization of the error model the relevant relations**: the
    floating-point iteration `v_{k+1} = fl(A v_k)` satisfies the perturbed
    recurrence `v_{k+1} = (A + ΔA_k) v_k` with `|ΔA_k| ≤ γ_n |A|`
    componentwise.  Each step is one `fl_matVec` with inner dimension `n`
    (from `matVec_backward_error`), so the per-step constant is `γ_n`;
    the statement uses the weaker constant `γ_{n+2}`, recovered in
    `computedMatPowVec_fl_matVec_gamma_add_two` by monotonicity. -/
theorem computedMatPowVec_fl_matVec (fp : FPModel) (n : ℕ)
    (A : Fin n → Fin n → ℝ) (v0 : Fin n → ℝ) (hn : gammaValid fp n) :
    ComputedMatPowVec n A (fl_matPowVecSeq fp n A v0) (gamma fp n) := by
  constructor
  intro k
  obtain ⟨ΔA, hΔ, heq⟩ :=
    matVec_backward_error fp n n A (fl_matPowVecSeq fp n A v0 k) hn
  refine ⟨ΔA, hΔ, fun i => ?_⟩
  show fl_matPowVecSeq fp n A v0 (k + 1) i = _
  simp only [fl_matPowVecSeq]
  exact heq i

/-- The concrete realization stated with the statement constant
    `γ_{n+2}` (valid since `γ_n ≤ γ_{n+2}`). -/
theorem computedMatPowVec_fl_matVec_gamma_add_two (fp : FPModel) (n : ℕ)
    (A : Fin n → Fin n → ℝ) (v0 : Fin n → ℝ)
    (hn2 : gammaValid fp (n + 2)) :
    ComputedMatPowVec n A (fl_matPowVecSeq fp n A v0) (gamma fp (n + 2)) :=
  (computedMatPowVec_fl_matVec fp n A v0
      (gammaValid_mono fp (Nat.le_add_right n 2) hn2)).mono
    (gamma_mono fp (Nat.le_add_right n 2) hn2)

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






















































































-- ============================================================
--   Limit form of the convergence conclusion
-- ============================================================

/-- **Computed powers tend to zero from a geometric decay bound**.

     states the conclusion of as the *limit*
    `fl(A^m) → 0` as `m → ∞`, whereas the results above establish only the
    geometric *bound* `‖v_m‖∞ ≤ C · q^m · ‖v_0‖∞` with `q < 1`.  This lemma
    supplies the missing step: any such geometric bound forces
    `‖v_m‖∞ → 0`.

    Reusable for both the Higham–Knight matrix-power and its
    diagonalizable/pseudospectral: apply it to the existential
    output `⟨C, q, _, _, hq1, hbound⟩` of the convergence theorem. Purely a
    real-analysis squeeze; introduces no assumption about `A`. -/
theorem computedMatPow_tendsto_zero_of_geometric (n : ℕ)
    (v : ℕ → (Fin n → ℝ)) (C q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ m, infNormVec (v m) ≤ C * q ^ m * infNormVec (v 0)) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ => q ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have htop : Filter.Tendsto (fun m => C * q ^ m * infNormVec (v 0))
      Filter.atTop (nhds 0) := by
    simpa using (hpow.const_mul C).mul_const (infNormVec (v 0))
  exact squeeze_zero (fun m => infNormVec_nonneg _) hbound htop

-- ============================================================
--   End-to-end conditional forms with the limit conclusion
-- ============================================================






























































-- ============================================================
--   Discharging `similarity_absorbs`: real-diagonalizable case (t = 1)
-- ============================================================


































































































































































-- ============================================================
--   Exact arithmetic:, real-diagonalizable case
-- ============================================================












































































































































































-- ============================================================
--   : weighted (Collatz–Wielandt) certificate form
-- ============================================================





































































































































end NumStability

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.BlockMatrices
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.DiagonalDominance
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.Factorization
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.GrowthBounds
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseMaximum
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.ActiveStageBounds
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.LocalGrowth
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.MatrixStageHistory
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.MatrixStages
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.ProductBounds
import ComputationalMathematics.Source.BlockFactorizations.Dominance.NormAndSchurBounds.SchurStageAnalysis

/-!
# Active Stage Products

This module formalizes the statements for
`.ActiveStageProducts`.
-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/--
    exact-κ matrix-stage-history product bound with `ρ_n <= 2` discharged
    from active-stage max-entry bounds for the matrix-product Schur table. -/
theorem
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_of_active_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    blockLUMatrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hLower
      (matrixStageHistoryGrowthFactor_le_two_of_active_stage_bound
        hm hr Ablk pivotInv hApos hActive)

/--
    source-strength conditional exact-κ matrix-stage-history product bound from
    a dimension-free triple-product max-entry estimate and the diagonal
    lower-update layer. -/
theorem
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1)
    (hProduct : ∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j))
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k))) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    blockLUMatrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hLower
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    dimension-aware exact-κ matrix-stage-history product bound.

    This composes the per-stage multiplier-bound product wrapper with the
    proved matrix-product active-stage bridge carrying the explicit
    `(r : ℝ)^2` max-entry matrix-multiplication factor.  The source-strength
    dimension-free active-stage proof remains a separate obligation. -/
theorem
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_with_dim_factor
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hActiveDom : SchurStageActiveColumnDom
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hLower
      (matrix_active_stage_bound_with_dim_factor
        hm hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
        hActiveDom hPivotInvBound)

/--
    dimension-aware exact-κ matrix-stage-history product bound from the
    diagonal lower-update layer.

    This replaces the raw active-column-dominance hypothesis in
    `matrix_stage_history_product_from_multiplier_bounds_exact_kappa_with_dim_factor`
    by the source -style diagonal update certificate, while still
    carrying the explicit `(r : ℝ)^2` matrix-product pivot budget. -/
theorem
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_with_dim_factor_of_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => (r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k))) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_with_dim_factor
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hLower
      invDiagBound stageInvDiagBound hDom hDiagBound
      (matrix_active_column_dominance_with_dim_factor
        hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hInitInv
        hPivotInvBound hDiagUpdate)
      hPivotInvBound

/--
    exact-κ matrix-stage-history product bound from local
    multiplier budgets at every active stage.

    This composes `stage_multiplier_bound_from_local_growth_budget`
    with
    `matrix_stage_history_product_from_multiplier_bounds_exact_kappa_of_active_stage_bound`.
    The theorem does not prove the local budget comparison; it isolates it in
    the `hBudget` hypothesis for each active pair. -/
theorem
    matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j) (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let G : Fin (m * r) → Fin (m * r) → ℝ :=
    matrixStageHistoryGrowthMatrix hN hm hr Ablk pivotInv
  let kappaA : ℝ :=
    maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
      maxEntryNormRect hN hN Ainv
  exact
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (by
        intro i j hji
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          hInvPivot i j hji
        have hpivot :
            pivotInv j.val =
              ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          matrix_invOf_eq_of_isRightInverse
            (schurStageMatrixBlock Ablk pivotInv j.val j j)
            (pivotInv j.val) (hPivotRight i j hji)
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val i i -
              schurStageMatrixBlock Ablk pivotInv j.val i j *
                ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) *
                schurStageMatrixBlock Ablk pivotInv j.val j i) := by
          simpa [blockLUSchurStepStageLocalSchurOfInv] using hInvSchur i j hji
        letI : Invertible
            (Matrix.fromBlocks
              (schurStageMatrixBlock Ablk pivotInv j.val j j)
              (schurStageMatrixBlock Ablk pivotInv j.val j i)
              (schurStageMatrixBlock Ablk pivotInv j.val i j)
              (schurStageMatrixBlock Ablk pivotInv j.val i i)) := by
          simpa [stageLocalBlockMatrix] using hInvFull i j hji
        have hStageLower :
            maxEntryNorm hr
                (schurStageMatrixBlock Ablk pivotInv j.val i j *
                  pivotInv j.val) ≤
              (n : ℝ) *
                ((growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                  (matrixStageHistoryGrowthMatrix
                    (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                  (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                      (blockMatrixFlatFin Ablk) *
                    maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) := by
          exact
            stage_multiplier_bound_from_local_growth_budget
              hr Ablk pivotInv i j hji (Uloc i j)
              hpivot
              (by
                simpa [stageLocalFlatMatrix,
                  stageLocalBlockMatrix] using!
                  hLocalApos i j hji)
              n hrn
              (by
                simpa [stageLocalFlatMatrix,
                  stageLocalBlockMatrix] using!
                  hA_le_U i j hji)
              (by
                simpa [blockLUSchurStepStageLocalSchurOfInv] using
                  hS_le_U i j hji)
              (hBudget i j hji)
        calc
          maxEntryNorm hr
              (schurStageMatrixBlock Ablk pivotInv j.val i j *
                pivotInv j.val)
              ≤ (n : ℝ) *
                  ((growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                    (matrixStageHistoryGrowthMatrix
                      (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                    (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                        (blockMatrixFlatFin Ablk) *
                      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :=
                hStageLower
          _ = (n : ℝ) *
                  (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                    (matrixStageHistoryGrowthMatrix
                      (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                    (blockMatrixFlatFin Ablk) *
                  maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) := by ring)
      hActive

/--
    exact-κ matrix-stage-history product bound from local
    multiplier budgets at every active stage.

    This is the companion to
    `matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound`;
    it has no `rho <= 2` side condition. -/
theorem
    matrix_stage_history_product_from_stage_local_budgets_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j) (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  exact
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (by
        intro i j hji
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          hInvPivot i j hji
        have hpivot :
            pivotInv j.val =
              ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          matrix_invOf_eq_of_isRightInverse
            (schurStageMatrixBlock Ablk pivotInv j.val j j)
            (pivotInv j.val) (hPivotRight i j hji)
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val i i -
              schurStageMatrixBlock Ablk pivotInv j.val i j *
                ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) *
                schurStageMatrixBlock Ablk pivotInv j.val j i) := by
          simpa [blockLUSchurStepStageLocalSchurOfInv] using hInvSchur i j hji
        letI : Invertible
            (Matrix.fromBlocks
              (schurStageMatrixBlock Ablk pivotInv j.val j j)
              (schurStageMatrixBlock Ablk pivotInv j.val j i)
              (schurStageMatrixBlock Ablk pivotInv j.val i j)
              (schurStageMatrixBlock Ablk pivotInv j.val i i)) := by
          simpa [stageLocalBlockMatrix] using hInvFull i j hji
        have hStageLower :
            maxEntryNorm hr
                (schurStageMatrixBlock Ablk pivotInv j.val i j *
                  pivotInv j.val) ≤
              (n : ℝ) *
                ((growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                  (matrixStageHistoryGrowthMatrix
                    (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                  (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                      (blockMatrixFlatFin Ablk) *
                    maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) := by
          exact
            stage_multiplier_bound_from_local_growth_budget
              hr Ablk pivotInv i j hji (Uloc i j)
              hpivot
              (by
                simpa [stageLocalFlatMatrix,
                  stageLocalBlockMatrix] using!
                  hLocalApos i j hji)
              n hrn
              (by
                simpa [stageLocalFlatMatrix,
                  stageLocalBlockMatrix] using!
                  hA_le_U i j hji)
              (by
                simpa [blockLUSchurStepStageLocalSchurOfInv] using
                  hS_le_U i j hji)
              (hBudget i j hji)
        calc
          maxEntryNorm hr
              (schurStageMatrixBlock Ablk pivotInv j.val i j *
                pivotInv j.val)
              ≤ (n : ℝ) *
                  ((growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                    (matrixStageHistoryGrowthMatrix
                      (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                    (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                        (blockMatrixFlatFin Ablk) *
                      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :=
                hStageLower
          _ = (n : ℝ) *
                  (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
                    (matrixStageHistoryGrowthMatrix
                      (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
                (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                    (blockMatrixFlatFin Ablk) *
                  maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) := by ring)

/--
    exact-κ matrix-stage-history `BlockLUFactSpec` witness from local
     multiplier budgets and exact pivot right-inverse data.

    This packages
    `matrix_stage_history_product_from_stage_local_budgets_exact_kappa`
    with the concrete matrix-stage reconstruction theorem. The
    local budget table remains the visible source obligation. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j) (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_budgets_exact_kappa
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn Uloc
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hA_le_U hS_le_U hBudget

/--
    exact-κ point-row matrix-stage-history `BlockLUFactSpec` witness from
    local multiplier budgets, active-stage `rho <= 2` data, and
    exact pivot right-inverse certificates. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j) (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn Uloc
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hA_le_U hS_le_U hBudget hActive

/--
    same local-budget witness package as
    `exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_pivot_right_inverse`,
    but the local `growthFactorEntry` positivity denominator is derived from
    the local full-stage invertibility hypothesis. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j)
          ((stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull) i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn Uloc
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hA_le_U hS_le_U hBudget

/--
    point-row local-budget witness package deriving the local
    `growthFactorEntry` positivity denominator from local full-stage
    invertibility. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (Uloc : Fin m → Fin m → Fin (r + r) → Fin (r + r) → ℝ)
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hA_le_U : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hS_le_U : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      maxEntryNormRect hr hr
          (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
            (hInvPivot i j hji)) ≤
        maxEntryNorm (Nat.add_pos_left hr r) (Uloc i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (Uloc i j)
          ((stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull) i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn Uloc
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hA_le_U hS_le_U hBudget hActive

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth budgets.

    Compared with
    `matrix_stage_history_product_from_stage_local_budgets_exact_kappa`,
    this wrapper chooses the local growth matrix to be the canonical local
     envelope and discharges the local initial/Schur containment
    hypotheses.  The remaining budget comparison is the real source
    obligation: local `ρ²κ` must be bounded by the ambient matrix-stage
    `ρ²κ`. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_budgets_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      (fun i j => stageLocalGrowthMatrix hr Ablk pivotInv i j)
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos
      (by
        intro i j _hji
        exact stageLocalGrowthMatrix_contains_initial
          hr Ablk pivotInv i j)
      (by
        intro i j hji
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          hInvPivot i j hji
        have hpivot :
            pivotInv j.val =
              ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          matrix_invOf_eq_of_isRightInverse
            (schurStageMatrixBlock Ablk pivotInv j.val j j)
            (pivotInv j.val) (hPivotRight i j hji)
        exact stageLocalGrowthMatrix_contains_schurOfInv
          hr Ablk pivotInv i j hpivot)
      hBudget

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth budgets plus active-stage `ρ <= 2` data.

    This is the companion to
    `matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa`. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_budgets_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      (fun i j => stageLocalGrowthMatrix hr Ablk pivotInv i j)
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos
      (by
        intro i j _hji
        exact stageLocalGrowthMatrix_contains_initial
          hr Ablk pivotInv i j)
      (by
        intro i j hji
        letI : Invertible
            (schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          hInvPivot i j hji
        have hpivot :
            pivotInv j.val =
              ⅟(schurStageMatrixBlock Ablk pivotInv j.val j j) :=
          matrix_invOf_eq_of_isRightInverse
            (schurStageMatrixBlock Ablk pivotInv j.val j j)
            (pivotInv j.val) (hPivotRight i j hji)
        exact stageLocalGrowthMatrix_contains_schurOfInv
          hr Ablk pivotInv i j hpivot)
      hBudget hActive

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth and an explicit inverse-ratio comparison.

    This refines
    `matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa`:
    the per-stage `rho^2 kappa` budget is no longer a black-box premise.  It is derived
    from the proved max-entry domination of the canonical local growth matrix
    by the matrix-stage history and the displayed inverse-ratio hypothesis,
    which is the remaining condition-number comparison. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos
      (by
        intro i j hji
        exact
          growthFactorEntry_sq_kappa_budget_le_of_growth_le_inv_ratio
            (Nat.add_pos_left hr r) (Nat.mul_pos hm hr)
            (stageLocalFlatMatrix Ablk pivotInv i j)
            (stageLocalGrowthMatrix hr Ablk pivotInv i j)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))
            (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv)
            Ainv
            (hLocalApos i j hji) hApos
            (stageLocalGrowthMatrix_le_matrixStageHistoryGrowthMatrix
              hm hr Ablk pivotInv i j hji)
            (hInverseRatio i j hji))

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth, active-stage `rho <= 2` data, and an explicit inverse-ratio
    comparison.

    This is the companion to
    `matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa`.
    The active-stage max-entry theorem and the inverse-ratio comparison remain
    visible source obligations. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos
      (by
        intro i j hji
        exact
          growthFactorEntry_sq_kappa_budget_le_of_growth_le_inv_ratio
            (Nat.add_pos_left hr r) (Nat.mul_pos hm hr)
            (stageLocalFlatMatrix Ablk pivotInv i j)
            (stageLocalGrowthMatrix hr Ablk pivotInv i j)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))
            (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv)
            Ainv
            (hLocalApos i j hji) hApos
            (stageLocalGrowthMatrix_le_matrixStageHistoryGrowthMatrix
              hm hr Ablk pivotInv i j hji)
            (hInverseRatio i j hji))
      hActive

/--
    exact-κ matrix-stage-history product bound from the stage-local
    inverse-ratio route and the source-strength conditional active-stage
    product-bound/diagonal-update layer.

    The inverse-ratio comparison and the dimension-free triple-product
    max-entry estimate remain explicit source obligations. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1)
    (hProduct : ∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j))
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k))) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos hInverseRatio
      (matrix_active_stage_bound_of_product_bound_diag_update
        hm hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table companion to
    `matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update`.

    The source-style reciprocal active-pivot table supplies the scalar pivot
    product premise through `pivot_inverse_bound_of_reciprocal`. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)))
    (hProduct : ∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j))
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k))) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos hInverseRatio
      invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    dimension-aware exact-κ matrix-stage-history product bound from the
    stage-local inverse-ratio route and the diagonal lower-update layer.

    This composes the explicit inverse-ratio comparison with the proved
    `(r : ℝ)^2` matrix-product active-stage route; it is not the source's
    dimension-free structured product proof. -/
theorem
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_with_dim_factor_of_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hPivotRight : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv j.val j j)
        (pivotInv j.val))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => (r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k))) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) := by
  exact
    matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hPivotRight hLocalApos hInverseRatio
      (matrix_active_stage_bound_with_dim_factor_of_diag_update
        hm hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hDiagUpdate)

/--
    exact-kappa matrix-stage-history `BlockLUFactSpec` witness from canonical
    stage-local growth, exact pivot right-inverse reconstruction data, and
    direct local-to-global `rho^2 kappa` budget comparisons. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hBudget

/--
    exact-kappa point-row matrix-stage-history `BlockLUFactSpec` witness from
    canonical stage-local growth, exact pivot right-inverse reconstruction
    data, direct budget comparisons, and active-stage bounds. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hBudget hActive

/--
    same direct-budget canonical-growth witness package as
    `exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse`,
    but the local `growthFactorEntry` positivity denominator is derived from
    the local full-stage invertibility hypothesis. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hBudget

/--
    point-row direct-budget canonical-growth witness package deriving the local
    `growthFactorEntry` positivity denominator from local full-stage
    invertibility. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hBudget : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hBudget hActive

/--
    determinant-nonzero canonical-growth witness package for the stage-local
    direct-budget route.

    This specializes the exact-κ stage-local surface to the repository's
    canonical inverse `nonsingInv` and derives the global positive denominator
    and right-inverse certificate from `det(blockMatrixFlatFin A) != 0`.  The
    per-stage local-to-global budget comparisons remain explicit. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
            maxEntryNormRect hN hN
              (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry hN (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                hN hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
              maxEntryNormRect hN hN
                (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
            maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hBudget
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse_of_local_invertible
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hBudget

/--
    determinant-nonzero point-row witness package for the canonical-growth
    stage-local direct-budget route.

    This is the companion to
    `exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_pivot_right_inverse_of_det_ne_zero`;
    the active-stage `rho <= 2` surface remains an explicit source obligation. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, ∀ hji : j.val < i.val,
      (growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (stageLocalFlatMatrix_pos_of_invertible_table
            hr Ablk pivotInv hInvFull i j hji)) ^ 2 *
        (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (stageLocalFlatMatrix Ablk pivotInv i j) *
          maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
            (nonsingInv (r + r)
              (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
            maxEntryNormRect hN hN
              (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    (∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) →
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
              maxEntryNormRect hN hN
                (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
            maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hBudget hActive
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_budgets_exact_kappa_of_active_stage_bound_of_pivot_right_inverse_of_local_invertible
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hBudget hActive

/--
    exact-κ matrix-stage-history `BlockLUFactSpec` witness from canonical
    stage-local growth, exact pivot right-inverse reconstruction data, and an
    explicit inverse-ratio comparison. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hInverseRatio

/--
    exact-κ point-row matrix-stage-history `BlockLUFactSpec` witness from
    canonical stage-local growth, exact pivot right-inverse reconstruction
    data, active-stage bounds, and an explicit inverse-ratio comparison. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_pivot_right_inverse
        Ablk pivotInv hPivotRightAll
  · simpa [L, U] using
      matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound
        hm hr Ablk pivotInv Ainv hApos hRight n hNn hrn
        hInvPivot hInvSchur hInvFull
        (fun i j _hji => hPivotRightAll j.val j.isLt)
        hLocalApos hInverseRatio hActive

/--
    `BlockLUFactSpec` witness from the stage-local inverse-ratio route and the
    source-strength conditional active-stage product-bound/diagonal-update
    layer. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1)
    (hProduct : ∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j))
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k))) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hLocalApos hInverseRatio
      (matrix_active_stage_bound_of_product_bound_diag_update
        hm hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table `BlockLUFactSpec` witness companion to
    `exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update_of_pivot_right_inverse`. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update_reciprocal_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)))
    (hProduct : ∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j))
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k))) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_product_bound_diag_update_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hLocalApos hInverseRatio
      invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    dimension-aware `BlockLUFactSpec` witness from the stage-local
    inverse-ratio route and the diagonal lower-update layer. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_with_dim_factor_of_diag_update_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j))
    (hInitInv : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hPivotInvBound : ∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => (r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k))) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull hLocalApos hInverseRatio
      (matrix_active_stage_bound_with_dim_factor_of_diag_update
        hm hr Ablk pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hDiagUpdate)

/--
    same witness package as
    `exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_pivot_right_inverse`,
    but the local `growthFactorEntry` positivity denominator is derived from
    the local full-stage invertibility hypothesis. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) *
            (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
              (matrixStageHistoryGrowthMatrix
                (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 3 *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hInverseRatio

/--
    point-row witness package with exact pivot right-inverse data and an
    explicit inverse-ratio comparison, deriving the local `growthFactorEntry`
    positivity denominator from local full-stage invertibility. -/
theorem
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound_of_pivot_right_inverse_of_local_invertible
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hPivotRightAll : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (hrn : (r : ℝ) ≤ (n : ℝ))
    (hInvPivot : ∀ i j : Fin m, j.val < i.val →
      Invertible (schurStageMatrixBlock Ablk pivotInv j.val j j))
    (hInvSchur : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      Invertible
        (@blockLUSchurStepStageLocalSchurOfInv m r Ablk pivotInv i j
          (hInvPivot i j hji)))
    (hInvFull : ∀ i j : Fin m, j.val < i.val →
      Invertible (stageLocalBlockMatrix Ablk pivotInv i j))
    (hInverseRatio : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) *
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
          (blockMatrixFlatFin Ablk) ≤
      maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j) ≤
          2 * blockMaxNorm hm hr Ablk) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) *
            (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
                (blockMatrixFlatFin Ablk) *
              maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) := by
  exact
    exists_blockLUFact_matrix_stage_history_product_from_stage_local_growth_inverse_ratio_exact_kappa_of_active_stage_bound_of_pivot_right_inverse
      hm hr Ablk pivotInv Ainv hPivotRightAll hApos hRight n hNn hrn
      hInvPivot hInvSchur hInvFull
      (stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull)
      hInverseRatio hActive

end NumStability

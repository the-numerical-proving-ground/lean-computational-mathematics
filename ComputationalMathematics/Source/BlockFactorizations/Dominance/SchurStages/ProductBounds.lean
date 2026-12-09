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
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.StageBudgetRecurrence
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.FactorProduct
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.ActiveStageBounds
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.BlockInverseBounds
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.LocalGrowth
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.MatrixStageHistory
import ComputationalMathematics.Source.BlockFactorizations.Dominance.SchurStages.MatrixStages
import ComputationalMathematics.Source.BlockFactorizations.Dominance.NormAndSchurBounds.SchurStageAnalysis

/-!
# Product Bounds

This module formalizes the statements for
`.ProductBounds`.
-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/--
    local source-facing product bridge using one common max-entry growth
    object.

    The theorem combines the lower-block premise with the
     upper-factor premise when the same growth matrix `G`
    contains the initial matrix, the current Schur complement, and the upper
    factor being multiplied.  It is local to one Schur step; the recursive GE
    bookkeeping that supplies those containments remains explicit. -/
theorem local_product_from_source_growthFactorEntry_exact_kappa
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hN : 0 < r + s)
    (A G Ufac : Fin (r + s) → Fin (r + s) → ℝ)
    (A11 : Matrix (Fin r) (Fin r) ℝ)
    (A12 : Matrix (Fin r) (Fin s) ℝ)
    (A21 : Matrix (Fin s) (Fin r) ℝ)
    (A22 : Matrix (Fin s) (Fin s) ℝ)
    [Invertible A11] [Invertible (A22 - A21 * ⅟A11 * A12)]
    [Invertible (Matrix.fromBlocks A11 A12 A21 A22)]
    (hA11_block : A11 =
      fun i j : Fin r =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA12_block : A12 =
      fun (i : Fin r) (j : Fin s) =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hA21_block : A21 =
      fun (i : Fin s) (j : Fin r) =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA22_block : A22 =
      fun i j : Fin s =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hApos : 0 < maxEntryNorm hN A)
    (n : ℕ)
    (hsn : (s : ℝ) ≤ (n : ℝ))
    (hA_le_G : maxEntryNorm hN A ≤ maxEntryNorm hN G)
    (hS_le_G :
      maxEntryNormRect hs hs (A22 - A21 * ⅟A11 * A12) ≤
        maxEntryNorm hN G)
    (hU_le_G : maxEntryNorm hN Ufac ≤ maxEntryNorm hN G) :
    maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) *
        maxEntryNorm hN Ufac ≤
      (n : ℝ) * (growthFactorEntry hN A G hApos) ^ 3 *
        (maxEntryNormRect hN hN A *
          maxEntryNormRect hN hN (nonsingInv (r + s) A)) *
        maxEntryNormRect hN hN A := by
  let rho : ℝ := growthFactorEntry hN A G hApos
  let kappaA : ℝ :=
    maxEntryNormRect hN hN A *
      maxEntryNormRect hN hN (nonsingInv (r + s) A)
  have hL :
      maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    simpa [rho, kappaA] using
      l21_premise_from_source_growthFactorEntry_exact_kappa
        hr hs hN A G A11 A12 A21 A22
        hA11_block hA12_block hA21_block hA22_block
        hApos n hsn hA_le_G hS_le_G
  have hU :
      maxEntryNorm hN Ufac ≤ rho * maxEntryNormRect hN hN A := by
    simpa [rho] using
      maxEntryNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN A G Ufac hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A G hApos
  have hkappa_nonneg : 0 ≤ kappaA := by
    exact mul_nonneg (maxEntryNormRect_nonneg hN hN A)
      (maxEntryNormRect_nonneg hN hN (nonsingInv (r + s) A))
  exact
    blockLUBudgetBlock_lu_normLU_bound_general
      (maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)))
      (maxEntryNorm hN Ufac)
      (maxEntryNormRect hN hN A)
      rho kappaA n
      (maxEntryNorm_nonneg hN Ufac)
      hrho_nonneg hkappa_nonneg hL hU

/--
    local source-facing point-row product bridge from the common growth-object
    form of and the additional source hypothesis `ρ_n <= 2`.

    As with
    `local_product_from_source_growthFactorEntry_exact_kappa`,
    this records the exact scalar consequence while keeping the recursive
    growth-object containments and the `ρ_n <= 2` row-dominance theorem
    explicit. -/
theorem blockLULocal_product_from_source_growthFactorEntry_exact_kappa
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hN : 0 < r + s)
    (A G Ufac : Fin (r + s) → Fin (r + s) → ℝ)
    (A11 : Matrix (Fin r) (Fin r) ℝ)
    (A12 : Matrix (Fin r) (Fin s) ℝ)
    (A21 : Matrix (Fin s) (Fin r) ℝ)
    (A22 : Matrix (Fin s) (Fin s) ℝ)
    [Invertible A11] [Invertible (A22 - A21 * ⅟A11 * A12)]
    [Invertible (Matrix.fromBlocks A11 A12 A21 A22)]
    (hA11_block : A11 =
      fun i j : Fin r =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA12_block : A12 =
      fun (i : Fin r) (j : Fin s) =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hA21_block : A21 =
      fun (i : Fin s) (j : Fin r) =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA22_block : A22 =
      fun i j : Fin s =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hApos : 0 < maxEntryNorm hN A)
    (n : ℕ)
    (hsn : (s : ℝ) ≤ (n : ℝ))
    (hA_le_G : maxEntryNorm hN A ≤ maxEntryNorm hN G)
    (hS_le_G :
      maxEntryNormRect hs hs (A22 - A21 * ⅟A11 * A12) ≤
        maxEntryNorm hN G)
    (hU_le_G : maxEntryNorm hN Ufac ≤ maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A G hApos ≤ 2) :
    maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) *
        maxEntryNorm hN Ufac ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN A *
          maxEntryNormRect hN hN (nonsingInv (r + s) A)) *
        maxEntryNormRect hN hN A := by
  let rho : ℝ := growthFactorEntry hN A G hApos
  let kappaA : ℝ :=
    maxEntryNormRect hN hN A *
      maxEntryNormRect hN hN (nonsingInv (r + s) A)
  have hL :
      maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    simpa [rho, kappaA] using
      l21_premise_from_source_growthFactorEntry_exact_kappa
        hr hs hN A G A11 A12 A21 A22
        hA11_block hA12_block hA21_block hA22_block
        hApos n hsn hA_le_G hS_le_G
  have hU :
      maxEntryNorm hN Ufac ≤ rho * maxEntryNormRect hN hN A := by
    simpa [rho] using
      maxEntryNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN A G Ufac hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A G hApos
  have hkappa_nonneg : 0 ≤ kappaA := by
    exact mul_nonneg (maxEntryNormRect_nonneg hN hN A)
      (maxEntryNormRect_nonneg hN hN (nonsingInv (r + s) A))
  exact
    point_row_from_growth
      (maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)))
      (maxEntryNorm hN Ufac)
      (maxEntryNormRect hN hN A)
      rho kappaA n
      (maxEntryNorm_nonneg hN Ufac)
      (maxEntryNormRect_nonneg hN hN A)
      hrho_nonneg
      (by simpa [rho] using hRho_le_two)
      hkappa_nonneg hL hU

/--
    local source-facing product bridge with a block upper factor.

    This is the block-norm version of
    `local_product_from_source_growthFactorEntry_exact_kappa`.
    The lower-left factor is the local block, while the upper
    factor may be an block upper factor. The remaining recursive
    GE bookkeeping is the containment hypothesis saying that this block upper
    factor is included in the same max-entry growth object `G`. -/
theorem local_block_product_from_source_growthFactorEntry_exact_kappa
    {r s mb rb : ℕ} (hr : 0 < r) (hs : 0 < s) (hN : 0 < r + s)
    (hmb : 0 < mb) (hrb : 0 < rb)
    (A G : Fin (r + s) → Fin (r + s) → ℝ)
    (Ufac : Fin mb → Fin mb → (Fin rb → Fin rb → ℝ))
    (A11 : Matrix (Fin r) (Fin r) ℝ)
    (A12 : Matrix (Fin r) (Fin s) ℝ)
    (A21 : Matrix (Fin s) (Fin r) ℝ)
    (A22 : Matrix (Fin s) (Fin s) ℝ)
    [Invertible A11] [Invertible (A22 - A21 * ⅟A11 * A12)]
    [Invertible (Matrix.fromBlocks A11 A12 A21 A22)]
    (hA11_block : A11 =
      fun i j : Fin r =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA12_block : A12 =
      fun (i : Fin r) (j : Fin s) =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hA21_block : A21 =
      fun (i : Fin s) (j : Fin r) =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA22_block : A22 =
      fun i j : Fin s =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hApos : 0 < maxEntryNorm hN A)
    (n : ℕ)
    (hsn : (s : ℝ) ≤ (n : ℝ))
    (hA_le_G : maxEntryNorm hN A ≤ maxEntryNorm hN G)
    (hS_le_G :
      maxEntryNormRect hs hs (A22 - A21 * ⅟A11 * A12) ≤
        maxEntryNorm hN G)
    (hU_le_G : blockMaxNorm hmb hrb Ufac ≤ maxEntryNorm hN G) :
    maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) *
        blockMaxNorm hmb hrb Ufac ≤
      (n : ℝ) * (growthFactorEntry hN A G hApos) ^ 3 *
        (maxEntryNormRect hN hN A *
          maxEntryNormRect hN hN (nonsingInv (r + s) A)) *
        maxEntryNormRect hN hN A := by
  let rho : ℝ := growthFactorEntry hN A G hApos
  let kappaA : ℝ :=
    maxEntryNormRect hN hN A *
      maxEntryNormRect hN hN (nonsingInv (r + s) A)
  have hL :
      maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    simpa [rho, kappaA] using
      l21_premise_from_source_growthFactorEntry_exact_kappa
        hr hs hN A G A11 A12 A21 A22
        hA11_block hA12_block hA21_block hA22_block
        hApos n hsn hA_le_G hS_le_G
  have hU :
      blockMaxNorm hmb hrb Ufac ≤ rho * maxEntryNormRect hN hN A := by
    simpa [rho] using
      blockMaxNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN hmb hrb A G Ufac hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A G hApos
  have hkappa_nonneg : 0 ≤ kappaA := by
    exact mul_nonneg (maxEntryNormRect_nonneg hN hN A)
      (maxEntryNormRect_nonneg hN hN (nonsingInv (r + s) A))
  exact
    blockLUBudgetBlock_lu_normLU_bound_general
      (maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)))
      (blockMaxNorm hmb hrb Ufac)
      (maxEntryNormRect hN hN A)
      rho kappaA n
      (blockMaxNorm_nonneg hmb hrb Ufac)
      hrho_nonneg hkappa_nonneg hL hU

/--
    block-upper-factor specialization of the local point-row product bridge.

    It combines the local lower block with a contained block upper
    factor and the additional source condition `ρ_n <= 2`. -/
theorem blockLULocal_block_product_from_source_growthFactorEntry_exact_kappa
    {r s mb rb : ℕ} (hr : 0 < r) (hs : 0 < s) (hN : 0 < r + s)
    (hmb : 0 < mb) (hrb : 0 < rb)
    (A G : Fin (r + s) → Fin (r + s) → ℝ)
    (Ufac : Fin mb → Fin mb → (Fin rb → Fin rb → ℝ))
    (A11 : Matrix (Fin r) (Fin r) ℝ)
    (A12 : Matrix (Fin r) (Fin s) ℝ)
    (A21 : Matrix (Fin s) (Fin r) ℝ)
    (A22 : Matrix (Fin s) (Fin s) ℝ)
    [Invertible A11] [Invertible (A22 - A21 * ⅟A11 * A12)]
    [Invertible (Matrix.fromBlocks A11 A12 A21 A22)]
    (hA11_block : A11 =
      fun i j : Fin r =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA12_block : A12 =
      fun (i : Fin r) (j : Fin s) =>
        A (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hA21_block : A21 =
      fun (i : Fin s) (j : Fin r) =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inl j : Fin r ⊕ Fin s)))
    (hA22_block : A22 =
      fun i j : Fin s =>
        A (finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin s))
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin s)))
    (hApos : 0 < maxEntryNorm hN A)
    (n : ℕ)
    (hsn : (s : ℝ) ≤ (n : ℝ))
    (hA_le_G : maxEntryNorm hN A ≤ maxEntryNorm hN G)
    (hS_le_G :
      maxEntryNormRect hs hs (A22 - A21 * ⅟A11 * A12) ≤
        maxEntryNorm hN G)
    (hU_le_G : blockMaxNorm hmb hrb Ufac ≤ maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A G hApos ≤ 2) :
    maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) *
        blockMaxNorm hmb hrb Ufac ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN A *
          maxEntryNormRect hN hN (nonsingInv (r + s) A)) *
        maxEntryNormRect hN hN A := by
  let rho : ℝ := growthFactorEntry hN A G hApos
  let kappaA : ℝ :=
    maxEntryNormRect hN hN A *
      maxEntryNormRect hN hN (nonsingInv (r + s) A)
  have hL :
      maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    simpa [rho, kappaA] using
      l21_premise_from_source_growthFactorEntry_exact_kappa
        hr hs hN A G A11 A12 A21 A22
        hA11_block hA12_block hA21_block hA22_block
        hApos n hsn hA_le_G hS_le_G
  have hU :
      blockMaxNorm hmb hrb Ufac ≤ rho * maxEntryNormRect hN hN A := by
    simpa [rho] using
      blockMaxNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN hmb hrb A G Ufac hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A G hApos
  have hkappa_nonneg : 0 ≤ kappaA := by
    exact mul_nonneg (maxEntryNormRect_nonneg hN hN A)
      (maxEntryNormRect_nonneg hN hN (nonsingInv (r + s) A))
  exact
    point_row_from_growth
      (maxEntryNormRect hs hr ((A21 * ⅟A11 : Matrix (Fin s) (Fin r) ℝ)))
      (blockMaxNorm hmb hrb Ufac)
      (maxEntryNormRect hN hN A)
      rho kappaA n
      (blockMaxNorm_nonneg hmb hrb Ufac)
      (maxEntryNormRect_nonneg hN hN A)
      hrho_nonneg
      (by simpa [rho] using hRho_le_two)
      hkappa_nonneg hL hU

/--
    assembled matrix-stage `L*U` product bound from per-stage multiplier
    bounds.

    This is the full-factor matrix-stage lift: the lower factor is
    `lowerFromMatrixStages`, the upper factor is
    `upperFromMatrixStages`, and the remaining
    source-specific obligation is the per-stage multiplier bound supplied by
     at every active pivot column. -/
theorem matrix_stage_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 3 * kappaA *
        maxEntryNormRect hN hN A0 := by
  let rho : ℝ := growthFactorEntry hN A0 G hApos
  have hL :
      blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    exact
      lowerFromMatrixStages_blockMaxNorm_bound
        hm hr Ablk pivotInv
        (by simpa [rho] using hId)
        (by
          intro i j hij
          simpa [rho] using hLower i j hij)
  have hU :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        rho * maxEntryNormRect hN hN A0 := by
    simpa [rho] using
      blockMaxNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN hm hr A0 G
        (upperFromMatrixStages Ablk pivotInv)
        hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A0 G hApos
  exact
    blockLUBudgetBlock_lu_normLU_bound_general
      (blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv))
      (blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv))
      (maxEntryNormRect hN hN A0)
      rho kappaA n
      (blockMaxNorm_nonneg hm hr
        (upperFromMatrixStages Ablk pivotInv))
      hrho_nonneg hKappa hL hU

/--
    assembled matrix-stage point-row specialization of the product
    lift from per-stage multiplier bounds and `ρ_n <= 2`. -/
theorem blockLUMatrix_stage_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A0 G hApos ≤ 2) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  let rho : ℝ := growthFactorEntry hN A0 G hApos
  have hL :
      blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) ≤
        (n : ℝ) * rho ^ 2 * kappaA := by
    exact
      lowerFromMatrixStages_blockMaxNorm_bound
        hm hr Ablk pivotInv
        (by simpa [rho] using hId)
        (by
          intro i j hij
          simpa [rho] using hLower i j hij)
  have hU :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        rho * maxEntryNormRect hN hN A0 := by
    simpa [rho] using
      blockMaxNorm_le_growthFactorEntry_mul_of_le_maxEntryNorm
        hN hm hr A0 G
        (upperFromMatrixStages Ablk pivotInv)
        hApos hU_le_G
  have hrho_nonneg : 0 ≤ rho := by
    simpa [rho] using growthFactorEntry_nonneg hN A0 G hApos
  exact
    point_row_from_growth
      (blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv))
      (blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv))
      (maxEntryNormRect hN hN A0)
      rho kappaA n
      (blockMaxNorm_nonneg hm hr
        (upperFromMatrixStages Ablk pivotInv))
      (maxEntryNormRect_nonneg hN hN A0)
      hrho_nonneg
      (by simpa [rho] using hRho_le_two)
      hKappa hL hU

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds.

    This is the witness version of
    `matrix_stage_product_from_multiplier_bounds`: once the
    assembled matrix-stage factors are known to reconstruct the input, the
    concrete `L` and `U` also satisfy the displayed product bound. -/
theorem exists_blockLUFact_matrix_stage_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hprod : ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages Ablk pivotInv i k s l *
          upperFromMatrixStages Ablk pivotInv k j l t =
        Ablk i j s t)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 3 * kappaA *
            maxEntryNormRect hN hN A0 := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_product_eq
        Ablk pivotInv hprod
  · simpa [L, U] using
      matrix_stage_product_from_multiplier_bounds
        hN hm hr A0 G Ablk pivotInv hApos n kappaA hKappa hId hLower hU_le_G

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds and the point-row growth hypothesis `ρ_n <= 2`. -/
theorem blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hprod : ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages Ablk pivotInv i k s l *
          upperFromMatrixStages Ablk pivotInv k j l t =
        Ablk i j s t)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A0 G hApos ≤ 2) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages Ablk pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages Ablk pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_product_eq
        Ablk pivotInv hprod
  · simpa [L, U] using
      blockLUMatrix_stage_product_from_multiplier_bounds
        hN hm hr A0 G Ablk pivotInv hApos n kappaA hKappa hId hLower hU_le_G
        hRho_le_two

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds and explicit pivot-left-inverse certificates. -/
theorem
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_left_inverse
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotLeft : ∀ k : ℕ, ∀ hk : k < m,
      IsLeftInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 3 * kappaA *
            maxEntryNormRect hN hN A0 := by
  exact
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds
      hN hm hr A0 G Ablk pivotInv
      (matrixStages_product_eq_of_pivot_left_inverse
        Ablk pivotInv hPivotLeft)
      hApos n kappaA hKappa hId hLower hU_le_G

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds, explicit pivot-left-inverse certificates, and `ρ_n <= 2`. -/
theorem
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_left_inverse
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotLeft : ∀ k : ℕ, ∀ hk : k < m,
      IsLeftInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A0 G hApos ≤ 2) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  exact
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds
      hN hm hr A0 G Ablk pivotInv
      (matrixStages_product_eq_of_pivot_left_inverse
        Ablk pivotInv hPivotLeft)
      hApos n kappaA hKappa hId hLower hU_le_G hRho_le_two

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds and exact pivot right-inverse certificates. -/
theorem
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_right_inverse
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 3 * kappaA *
            maxEntryNormRect hN hN A0 := by
  exact
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_left_inverse
      hN hm hr A0 G Ablk pivotInv
      (pivot_left_inverse_of_pivot_right_inverse
        Ablk pivotInv hPivotRight)
      hApos n kappaA hKappa hId hLower hU_le_G

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds, exact pivot right-inverse certificates, and `ρ_n <= 2`. -/
theorem
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_right_inverse
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A0 G hApos ≤ 2) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  exact
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_left_inverse
      hN hm hr A0 G Ablk pivotInv
      (pivot_left_inverse_of_pivot_right_inverse
        Ablk pivotInv hPivotRight)
      hApos n kappaA hKappa hId hLower hU_le_G hRho_le_two

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds and canonical active pivots `pivotInv k = nonsingInv pivot_k`.

    This removes the explicit pivot right-inverse certificate from the
     product-witness surface once the active pivot determinant table
    and canonical inverse table are supplied. -/
theorem
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivotInv_eq_nonsingInv
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock Ablk pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 3 * kappaA *
            maxEntryNormRect hN hN A0 := by
  exact
    exists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_right_inverse
      hN hm hr A0 G Ablk pivotInv
      (pivot_right_inverse_of_pivotInv_eq_nonsingInv
        Ablk pivotInv hPivotDet hPivotInv)
      hApos n kappaA hKappa hId hLower hU_le_G

/--
    assembled matrix-stage `BlockLUFactSpec` witness from per-stage multiplier
    bounds, `ρ_n <= 2`, and canonical active pivots
    `pivotInv k = nonsingInv pivot_k`. -/
theorem
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivotInv_eq_nonsingInv
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 G : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock Ablk pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock Ablk pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩))
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) * (growthFactorEntry hN A0 G hApos) ^ 2 * kappaA)
    (hU_le_G :
      blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
        maxEntryNorm hN G)
    (hRho_le_two : growthFactorEntry hN A0 G hApos ≤ 2) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r Ablk L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤
          8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  exact
    blockLUExists_blockLUFact_matrix_stage_product_from_multiplier_bounds_of_pivot_right_inverse
      hN hm hr A0 G Ablk pivotInv
      (pivot_right_inverse_of_pivotInv_eq_nonsingInv
        Ablk pivotInv hPivotDet hPivotInv)
      hApos n kappaA hKappa hId hLower hU_le_G hRho_le_two

/--
    assembled matrix-stage product bound using the finite matrix-stage history
    as the growth object.

    This specializes
    `matrix_stage_product_from_multiplier_bounds` by
    discharging the assembled-upper containment with
    `matrixStageHistoryGrowthMatrix_contains_upperFromMatrixStages`. -/
theorem matrix_stage_history_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) *
        (growthFactorEntry hN A0
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry hN A0
            (matrixStageHistoryGrowthMatrix
              hN hm hr Ablk pivotInv) hApos) ^ 2 * kappaA) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry hN A0
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 3 * kappaA *
        maxEntryNormRect hN hN A0 := by
  exact
    matrix_stage_product_from_multiplier_bounds
      hN hm hr A0
      (matrixStageHistoryGrowthMatrix
        hN hm hr Ablk pivotInv)
      Ablk pivotInv hApos n kappaA hKappa hId hLower
      (matrixStageHistoryGrowthMatrix_contains_upperFromMatrixStages
        hN hm hr Ablk pivotInv)

/--
    point-row specialization of the assembled matrix-stage product bound using
    the finite matrix-stage history as the growth object. -/
theorem blockLUMatrix_stage_history_product_from_multiplier_bounds
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A0 : Fin N → Fin N → ℝ)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hApos : 0 < maxEntryNorm hN A0)
    (n : ℕ) (kappaA : ℝ)
    (hKappa : 0 ≤ kappaA)
    (hId :
      1 ≤ (n : ℝ) *
        (growthFactorEntry hN A0
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 2 * kappaA)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry hN A0
            (matrixStageHistoryGrowthMatrix
              hN hm hr Ablk pivotInv) hApos) ^ 2 * kappaA)
    (hRho_le_two :
      growthFactorEntry hN A0
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos ≤ 2) :
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) * kappaA * maxEntryNormRect hN hN A0 := by
  exact
    blockLUMatrix_stage_product_from_multiplier_bounds
      hN hm hr A0
      (matrixStageHistoryGrowthMatrix
        hN hm hr Ablk pivotInv)
      Ablk pivotInv hApos n kappaA hKappa hId hLower
      (matrixStageHistoryGrowthMatrix_contains_upperFromMatrixStages
        hN hm hr Ablk pivotInv)
      hRho_le_two

/--
    exact-κ matrix-stage-history product bound for the flattened source block
    matrix.

    Compared with
    `matrix_stage_history_product_from_multiplier_bounds`,
    this wrapper discharges the diagonal lower-factor budget
    `1 <= nρ^2κ(A)` from a right inverse of the flattened input, the finite
    stage-history containment of that input, and the dimension comparison
    `(m*r : ℝ) <= n`.  The per-stage multiplier bounds remain explicit. -/
theorem matrix_stage_history_product_from_multiplier_bounds_exact_kappa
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
  let G : Fin (m * r) → Fin (m * r) → ℝ :=
    matrixStageHistoryGrowthMatrix hN hm hr Ablk pivotInv
  let kappaA : ℝ :=
    maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
      maxEntryNormRect hN hN Ainv
  have hKappa : 0 ≤ kappaA := by
    exact mul_nonneg
      (maxEntryNormRect_nonneg hN hN (blockMatrixFlatFin Ablk))
      (maxEntryNormRect_nonneg hN hN Ainv)
  have hA_le_G : maxEntryNorm hN (blockMatrixFlatFin Ablk) ≤ maxEntryNorm hN G := by
    simpa [hN, G] using
      matrixStageHistoryGrowthMatrix_contains_flat_initial
        hm hr Ablk pivotInv
  have hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN (blockMatrixFlatFin Ablk) G hApos) ^ 2 *
        kappaA := by
    exact
      lower_diagonal_budget_from_right_inverse_growth
        hN (blockMatrixFlatFin Ablk) G Ainv hApos hRight n hNn hA_le_G
  simpa [hN, G, kappaA] using
    matrix_stage_history_product_from_multiplier_bounds
      hN hm hr (blockMatrixFlatFin Ablk) Ablk pivotInv hApos
      n kappaA hKappa hId
      (by
        intro i j hij
        simpa [hN, G, kappaA] using hLower i j hij)

/--
    point-row exact-κ specialization of the matrix-stage-history product bound
    for the flattened source block matrix. -/
theorem blockLUMatrix_stage_history_product_from_multiplier_bounds_exact_kappa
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
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
  have hKappa : 0 ≤ kappaA := by
    exact mul_nonneg
      (maxEntryNormRect_nonneg hN hN (blockMatrixFlatFin Ablk))
      (maxEntryNormRect_nonneg hN hN Ainv)
  have hA_le_G : maxEntryNorm hN (blockMatrixFlatFin Ablk) ≤ maxEntryNorm hN G := by
    simpa [hN, G] using
      matrixStageHistoryGrowthMatrix_contains_flat_initial
        hm hr Ablk pivotInv
  have hId :
      1 ≤ (n : ℝ) * (growthFactorEntry hN (blockMatrixFlatFin Ablk) G hApos) ^ 2 *
        kappaA := by
    exact
      lower_diagonal_budget_from_right_inverse_growth
        hN (blockMatrixFlatFin Ablk) G Ainv hApos hRight n hNn hA_le_G
  simpa [hN, G, kappaA] using
    blockLUMatrix_stage_history_product_from_multiplier_bounds
      hN hm hr (blockMatrixFlatFin Ablk) Ablk pivotInv hApos
      n kappaA hKappa hId
      (by
        intro i j hij
        simpa [hN, G, kappaA] using hLower i j hij)
      (by simpa [hN, G] using hRho_le_two)

/-- feeding:
    per-stage matrix-product multiplier bounds from source-shaped local
    lower-block budgets.

    This is the source-shaped alternative to assuming the final squared
    ambient multiplier budget directly.  For every active multiplier block, it
    accepts a local lower-block estimate of the form
    `r * rhoLocal * kappaLocal`, together with the statement scalar comparisons
    `rhoLocal <= rhoFull` and `kappaLocal <= rhoFull * kappaFull`, and returns
    the exact per-stage hypothesis consumed by the matrix-stage and
     product wrappers. -/
theorem multiplier_bounds_from_source_lblock_budgets_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (rhoLocal kappaLocal : Fin m → Fin m → ℝ)
    (hLocal : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j)
    (hRhoLocal_nonneg : ∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j)
    (hRhoLocal_le : ∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)) :
    ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (n : ℝ) *
          (growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
            (matrixStageHistoryGrowthMatrix
              (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos) ^ 2 *
          (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
              (blockMatrixFlatFin Ablk) *
            maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let rhoFull : ℝ :=
    growthFactorEntry hN (blockMatrixFlatFin Ablk)
      (matrixStageHistoryGrowthMatrix
        hN hm hr Ablk pivotInv) hApos
  let kappaFull : ℝ :=
    maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
      maxEntryNormRect hN hN Ainv
  have hr_le_mr_nat : r ≤ m * r := by
    nth_rewrite 1 [← Nat.one_mul r]
    exact Nat.mul_le_mul_right r (Nat.succ_le_of_lt hm)
  have hrn : (r : ℝ) ≤ (n : ℝ) := by
    exact le_trans (by exact_mod_cast hr_le_mr_nat) hNn
  have hrhoFull_nonneg : 0 ≤ rhoFull := by
    simpa [rhoFull] using
      growthFactorEntry_nonneg hN (blockMatrixFlatFin Ablk)
        (matrixStageHistoryGrowthMatrix
          hN hm hr Ablk pivotInv) hApos
  have hkappaFull_nonneg : 0 ≤ kappaFull := by
    exact mul_nonneg
      (maxEntryNormRect_nonneg hN hN (blockMatrixFlatFin Ablk))
      (maxEntryNormRect_nonneg hN hN Ainv)
  intro i j hij
  have hBudget :
      (r : ℝ) * rhoLocal i j * kappaLocal i j ≤
        (n : ℝ) * rhoFull ^ 2 * kappaFull :=
    stage_local_source_lblock_budget_le_of_bound
      (hs_nonneg := Nat.cast_nonneg r) (hsn := hrn)
      (hrho_nonneg := hrhoFull_nonneg)
      (hrhoTail_nonneg := hRhoLocal_nonneg i j hij)
      (hkappa_nonneg := hkappaFull_nonneg)
      (hTail := by simpa [hN, rhoFull] using hRhoLocal_le i j hij)
      (hCond := by simpa [hN, rhoFull, kappaFull] using hKappaLocal_le i j hij)
  exact le_trans (hLocal i j hij)
    (by simpa [hN, rhoFull, kappaFull] using hBudget)

/--
    exact-κ matrix-stage-history product bound from source-shaped local
     lower-block budgets.

    This wrapper composes
    `multiplier_bounds_from_source_lblock_budgets_exact_kappa`
    with the existing assembled matrix-stage product theorem.  It still leaves
    the local lower-block budgets and the source scalar comparisons visible. -/
theorem matrix_stage_history_product_from_source_lblock_budgets_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (rhoLocal kappaLocal : Fin m → Fin m → ℝ)
    (hLocal : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j)
    (hRhoLocal_nonneg : ∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j)
    (hRhoLocal_le : ∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_source_lblock_budgets_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn rhoLocal kappaLocal
        hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le)

/--
    point-row exact-κ matrix-stage-history product bound from source-shaped
    local lower-block budgets and the source `rho <= 2` side
    condition. -/
theorem blockLUMatrix_stage_history_product_from_source_lblock_budgets_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (rhoLocal kappaLocal : Fin m → Fin m → ℝ)
    (hLocal : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j)
    (hRhoLocal_nonneg : ∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j)
    (hRhoLocal_le : ∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_source_lblock_budgets_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn rhoLocal kappaLocal
        hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le)
      hRho_le_two

/--
    point-row exact-κ matrix-stage-history product bound from source-shaped
    local lower-block budgets and the matrix-stage BDD
    `rho <= 2` proof layer.

    This is the source-lower-block-budget analogue of the inverse-bound
    `..._of_product_bound_diag_update` theorem: it removes the raw
    `rho <= 2` premise by using the diagonal-update/product-bound route for
    The source scalar comparison table and the product-bound
    assumptions remain explicit. -/
theorem
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (rhoLocal kappaLocal : Fin m → Fin m → ℝ)
    (hLocal : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j)
    (hRhoLocal_nonneg : ∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j)
    (hRhoLocal_le : ∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    blockLUMatrix_stage_history_product_from_source_lblock_budgets_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table form of
    `matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update`.

    This accepts the source-style active reciprocal pivot table from
     and derives the scalar pivot-product bound internally. -/
theorem
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
    (rhoLocal kappaLocal : Fin m → Fin m → ℝ)
    (hLocal : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j)
    (hRhoLocal_nonneg : ∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j)
    (hRhoLocal_le : ∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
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
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
      invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k))
        hReciprocal)
      hProduct hDiagUpdate

/--
    exact-κ matrix-stage-history product bound from the canonical
    stage-local-growth source comparison route.

    This composes the source local lower-block estimate
    `multiplier_bounds_from_stageLocalGrowth_source_comparisons_exact_kappa`
    with the assembled product wrapper. Thus the local
    lower-block estimate is discharged by the canonical stage-local growth
    object; the source scalar comparisons `rhoLocal <= rhoFull` and
    `kappaLocal <= rhoFull * kappaFull` remain explicit. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hRhoLocal_le : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_source_comparisons_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le)

/--
    point-row exact-κ matrix-stage-history product bound from the canonical
    stage-local-growth source comparison route and the source `rho <= 2`
    side condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hRhoLocal_le : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_source_comparisons_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le)
      hRho_le_two

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth, an explicit local/global base comparison, and the source condition
    comparison.

    Compared with
    `matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa`,
    this wrapper discharges the raw `rhoLocal <= rhoFull` premise from the
    explicit denominator/base comparison
    `||A||_max <= ||A_local||_max`. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hBaseLocal : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk) ≤
        maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_base_comparisons_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hLocalApos hBaseLocal hKappaLocal_le)

/--
    point-row exact-κ matrix-stage-history product bound from canonical
    stage-local growth, an explicit local/global base comparison, the source
    condition comparison, and the source `rho <= 2` side condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hBaseLocal : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk) ≤
        maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_base_comparisons_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hLocalApos hBaseLocal hKappaLocal_le)
      hRho_le_two

/--
    point-row exact-κ matrix-stage-history product bound from the canonical
    stage-local-growth source comparison route and the matrix-stage BDD
    `rho <= 2` proof layer.

    This is the canonical stage-local-growth analogue of
    `matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update`:
    it removes the raw `rho <= 2` premise by using the
    diagonal-update/product-bound route, while the local-to-full scalar
    comparison table and active product/update assumptions remain explicit. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hRhoLocal_le : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table companion to the source-comparison product/update route.

    The -style reciprocal table supplies the scalar pivot-product
    premise consumed by the existing matrix-stage product/update bridge. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hRhoLocal_le : ∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos)
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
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
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le invDiagBound
      stageInvDiagBound hDom hDiagBound hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    point-row exact-κ matrix-stage-history product bound from the
    base-comparison stage-local-growth route and the matrix-stage BDD
    `rho <= 2` proof layer.

    This removes both the raw `rhoLocal <= rhoFull` premise and the raw
    `rho <= 2` premise, replacing them by the explicit base comparison, the
    condition comparison, and active product/update data. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hBaseLocal : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk) ≤
        maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hBaseLocal hKappaLocal_le
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table companion to the base-comparison product/update route.

    The -style reciprocal table supplies the scalar pivot-product
    premise consumed by the existing matrix-stage product/update bridge. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hBaseLocal : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk) ≤
        maxEntryNorm (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j))
    (hKappaLocal_le : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr)
            (blockMatrixFlatFin Ablk) *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv))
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
    matrix_stage_history_product_from_stageLocalGrowth_base_comparisons_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hBaseLocal hKappaLocal_le invDiagBound
      stageInvDiagBound hDom hDiagBound hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth and an explicit local-inverse upper bound.

    This composes
    `multiplier_bounds_from_stageLocalGrowth_inverse_bound_exact_kappa`
    with the assembled product wrapper. The remaining visible
    source obligation is the local inverse comparison
    `||A_local^{-1}|| <= rhoFull * ||A^{-1}||`. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) :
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
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_inverse_bound_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hInvLocal_le)

/--
    point-row exact-κ matrix-stage-history product bound from canonical
    stage-local growth, an explicit local-inverse upper bound, and the source
    `rho <= 2` side condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_inverse_bound_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hInvLocal_le)
      hRho_le_two

/--
    exact-κ matrix-stage-history product bound from canonical stage-local
    growth and a plain local-inverse comparison.

    This composes
    `multiplier_bounds_from_stageLocalGrowth_plain_inverse_bound_exact_kappa`
    with the assembled product wrapper. The remaining visible source
    obligation is now the sharper inverse comparison
    `||A_local^{-1}||_max <= ||A^{-1}||_max`, with the extra `rhoFull` factor
    supplied internally by growth nonvacuity. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv) :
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
    matrix_stage_history_product_from_multiplier_bounds_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hInvLocal_le)

/--
    point-row exact-κ matrix-stage-history product bound from canonical
    stage-local growth, a plain local-inverse comparison, and the source
    `rho <= 2` side condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
    (hRho_le_two :
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos ≤ 2) :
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
      hm hr Ablk pivotInv Ainv hApos hRight n hNn
      (multiplier_bounds_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
        hm hr Ablk pivotInv Ainv hApos n hNn hInvPivot hInvSchur hInvFull
        hPivotRight hInvLocal_le)
      hRho_le_two

/--
    determinant-nonzero canonical-inverse matrix-stage-history product bound
    from canonical stage-local growth and the plain local-inverse comparison.

    This is the `nonsingInv`/`det != 0` variant of
    `matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa`.
    It derives the full positive denominator and right-inverse certificate
    from `det(blockMatrixFlatFin Ablk) != 0`; the Schur-tail inverse comparison
    remains the explicit source obligation. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect hN hN
          (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le

/--
    determinant-nonzero canonical-inverse point-row product bound from the
    plain local-inverse comparison route and the source `rho <= 2` side
    condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect hN hN
          (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (growthFactorEntry hN (blockMatrixFlatFin Ablk)
        (matrixStageHistoryGrowthMatrix
          hN hm hr Ablk pivotInv) hApos ≤ 2) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le hRho_le_two
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le hRho_le_two

/--
    exact-kappa matrix-stage-history product bound from the plain
    stage-local inverse comparison and the source-strength conditional
    active-stage product-bound/diagonal-update layer.

    This replaces the raw `rho <= 2` premise in
    `blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa`
    by the existing matrix-stage proof layer. The plain local
    inverse comparison and the dimension-free triple-product max-entry estimate
    remain explicit source obligations. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    exact-kappa matrix-stage-history product bound from the plain
    stage-local inverse comparison and reciprocal-table product/update data.

    This is the reciprocal-table companion to
    `matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update`. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    dimension-aware exact-kappa matrix-stage-history product bound from the
    plain stage-local inverse comparison and the diagonal lower-update layer.

    This is the proved `(r : ℝ)^2` matrix-product route; it does not assert the
    source's dimension-free structured product estimate. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_with_dim_factor_of_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le
      (matrixStageHistoryGrowthFactor_le_two_with_dim_factor_of_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hDiagUpdate)

/--
    determinant-nonzero canonical-inverse product bound from the plain
    inverse-comparison route and the source-strength product-bound/
    diagonal-update `rho <= 2` proof layer. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect hN hN
          (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    (∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hPivotInvBound hProduct hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull hPivotRight
      hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      hPivotInvBound hProduct hDiagUpdate

/--
    determinant-nonzero canonical-inverse product bound from the plain
    inverse-comparison route and reciprocal-table product/update data. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update_reciprocal_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect hN hN
          (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    SchurStageActivePivotInvReciprocal
      stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hReciprocal hProduct hDiagUpdate
  exact
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_of_product_bound_diag_update_of_det_ne_zero
      hm hr Ablk pivotInv hdet n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    determinant-nonzero canonical-inverse product bound from the plain
    inverse-comparison route and the dimension-aware diagonal-update layer. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_with_dim_factor_of_diag_update_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        maxEntryNormRect hN hN
          (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    (∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => (r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hPivotInvBound hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_plain_inverse_bound_exact_kappa_with_dim_factor_of_diag_update
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull hPivotRight
      hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      hPivotInvBound hDiagUpdate

/--
    exact-κ matrix-stage-history product bound from the direct stage-local
    inverse-bound route and the source-strength conditional active-stage
    product-bound/diagonal-update layer.

    This replaces the raw `rho <= 2` premise in
    `blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa`
    by the existing matrix-stage proof layer. The local inverse
    comparison and the dimension-free triple-product max-entry estimate remain
    explicit source obligations. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le
      (matrixStageHistoryGrowthFactor_le_two_of_product_bound_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hProduct hDiagUpdate)

/--
    reciprocal-table companion to the direct stage-local inverse-bound
    product/update route. The reciprocal certificate supplies the
    scalar pivot-product premise used by the existing source-strength wrapper. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    dimension-aware exact-κ matrix-stage-history product bound from the direct
    stage-local inverse-bound route and the diagonal lower-update layer.

    This is the proved `(r : ℝ)^2` matrix-product route; it does not assert the
    source's dimension-free structured product estimate. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_with_dim_factor_of_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Ainv : Fin (m * r) → Fin (m * r) → ℝ)
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk))
    (hRight : IsRightInverse (m * r) (blockMatrixFlatFin Ablk) Ainv)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
    (hInvLocal_le : ∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr Ablk pivotInv) hApos *
          maxEntryNormRect (Nat.mul_pos hm hr) (Nat.mul_pos hm hr) Ainv)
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
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
      hm hr Ablk pivotInv Ainv hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le
      (matrixStageHistoryGrowthFactor_le_two_with_dim_factor_of_diag_update
        hm hr Ablk pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
        hInitInv hPivotInvBound hDiagUpdate)

/--
    determinant-nonzero canonical-inverse matrix-stage-history product bound
    from the direct stage-local inverse-bound route.

    This is the `nonsingInv`/`det != 0` variant of
    `matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa`:
    the full-matrix positive denominator and right-inverse certificate are
    derived from `det(blockMatrixFlatFin Ablk) != 0`; the local inverse
    comparison remains visible. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le

/--
    determinant-nonzero canonical-inverse point-row product bound from the
    direct stage-local inverse-bound route and the source `rho <= 2` side
    condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (growthFactorEntry hN (blockMatrixFlatFin Ablk)
        (matrixStageHistoryGrowthMatrix
          hN hm hr Ablk pivotInv) hApos ≤ 2) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le hRho_le_two
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le hRho_le_two

/--
    determinant-nonzero canonical-inverse product bound from the direct
    inverse-bound route and the source-strength product-bound/diagonal-update
    `rho <= 2` proof layer. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    (∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hPivotInvBound hProduct hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv hPivotInvBound hProduct hDiagUpdate

/--
    determinant-nonzero reciprocal-table companion to the direct inverse-bound
    product/update route. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update_reciprocal_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    SchurStageActivePivotInvReciprocal
      stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hReciprocal hProduct hDiagUpdate
  exact
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_of_product_bound_diag_update_of_det_ne_zero
      hm hr Ablk pivotInv hdet n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv
      (pivot_inverse_bound_of_reciprocal
        stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) hReciprocal)
      hProduct hDiagUpdate

/--
    determinant-nonzero canonical-inverse product bound from the direct
    inverse-bound route and the dimension-aware diagonal-update layer. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_with_dim_factor_of_diag_update_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j)) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    (∀ k : ℕ, ∀ hk : k < m,
      ((r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) *
          stageInvDiagBound k ⟨k, hk⟩ ≤
        1) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => (r : ℝ) ^ 2 * maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
    hPivotInvBound hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_inverse_bound_exact_kappa_with_dim_factor_of_diag_update
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hInvLocal_le invDiagBound stageInvDiagBound hDom hDiagBound
      hInitInv hPivotInvBound hDiagUpdate

/--
    determinant-nonzero canonical-inverse matrix-stage-history product bound
    from the canonical stage-local-growth source comparison route.

    This is the `nonsingInv`/`det != 0` variant of
    `matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa`:
    the full-matrix positive denominator and right-inverse certificate are
    derived from `det(blockMatrixFlatFin Ablk) != 0`. -/
theorem
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j) :=
      stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hRhoLocal_le hKappaLocal_le
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  let hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j) :=
    stageLocalFlatMatrix_pos_of_invertible_table
      hr Ablk pivotInv hInvFull
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le

/--
    determinant-nonzero canonical-inverse point-row product bound from the
    canonical stage-local-growth source comparison route and the source
    `rho <= 2` side condition. -/
theorem
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ))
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
        (pivotInv j.val)) :
    let hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j) :=
      stageLocalFlatMatrix_pos_of_invertible_table
        hr Ablk pivotInv hInvFull
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    (∀ i j : Fin m, ∀ hji : j.val < i.val,
      growthFactorEntry (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j)
          (stageLocalGrowthMatrix hr Ablk pivotInv i j)
          (hLocalApos i j hji) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, ∀ _hji : j.val < i.val,
      (maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (stageLocalFlatMatrix Ablk pivotInv i j) *
        maxEntryNormRect (Nat.add_pos_left hr r) (Nat.add_pos_left hr r)
          (nonsingInv (r + r)
            (stageLocalFlatMatrix Ablk pivotInv i j))) ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    (growthFactorEntry hN (blockMatrixFlatFin Ablk)
        (matrixStageHistoryGrowthMatrix
          hN hm hr Ablk pivotInv) hApos ≤ 2) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro hRhoLocal_le hKappaLocal_le hRho_le_two
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  let hLocalApos : ∀ i j : Fin m, ∀ _hji : j.val < i.val,
      0 < maxEntryNorm (Nat.add_pos_left hr r)
        (stageLocalFlatMatrix Ablk pivotInv i j) :=
    stageLocalFlatMatrix_pos_of_invertible_table
      hr Ablk pivotInv hInvFull
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    blockLUMatrix_stage_history_product_from_stageLocalGrowth_source_comparisons_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn hInvPivot hInvSchur hInvFull
      hPivotRight hLocalApos hRhoLocal_le hKappaLocal_le hRho_le_two

/--
    determinant-nonzero canonical-inverse matrix-stage-history product bound
    from source-shaped local lower-block budgets. -/
theorem
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    ∀ rhoLocal kappaLocal : Fin m → Fin m → ℝ,
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j) →
    (∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j) →
    (∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      (n : ℝ) *
        (growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) ^ 3 *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro rhoLocal kappaLocal hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le

/--
    determinant-nonzero canonical-inverse point-row matrix-stage-history
    product bound from source-shaped local lower-block budgets. -/
theorem
    blockLUMatrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    ∀ rhoLocal kappaLocal : Fin m → Fin m → ℝ,
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j) →
    (∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j) →
    (∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    (growthFactorEntry hN (blockMatrixFlatFin Ablk)
        (matrixStageHistoryGrowthMatrix
          hN hm hr Ablk pivotInv) hApos ≤ 2) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro rhoLocal kappaLocal hLocal hRhoLocal_nonneg hRhoLocal_le
    hKappaLocal_le hRho_le_two
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    blockLUMatrix_stage_history_product_from_source_lblock_budgets_exact_kappa
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le hRho_le_two

/--
    determinant-nonzero canonical-inverse point-row product bound from
    source-shaped local lower-block budgets and the matrix-stage
    BDD `rho <= 2` proof layer.

    This derives both the canonical inverse certificate and the final
    `rho <= 2` side condition from source-style data: determinant
    nonsingularity supplies `nonsingInv`, while the diagonal-update/product
    route supplies the matrix-stage growth-factor bound. -/
theorem
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_det_ne_zero_of_product_bound_diag_update
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    ∀ rhoLocal kappaLocal : Fin m → Fin m → ℝ,
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j) →
    (∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j) →
    (∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    (∀ k : ℕ, ∀ hk : k < m,
      maxEntryNorm hr (pivotInv k) * stageInvDiagBound k ⟨k, hk⟩ ≤ 1) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro rhoLocal kappaLocal hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
    invDiagBound stageInvDiagBound hDom hDiagBound hInitInv hPivotInvBound
    hProduct hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
      invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      hPivotInvBound hProduct hDiagUpdate

/--
    determinant-nonzero canonical-inverse point-row product bound from
    source-shaped local lower-block budgets and reciprocal
    matrix-stage BDD data.

    This is the reciprocal-table companion to
    `matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_det_ne_zero_of_product_bound_diag_update`:
    determinant nonsingularity supplies the canonical full inverse, while the
    active reciprocal table supplies the scalar pivot-product premise used by
    the diagonal-update/product-bound `rho <= 2` route. -/
theorem
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_det_ne_zero_of_product_bound_diag_update_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (Ablk : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin Ablk :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (n : ℕ) (hNn : ((m * r : ℕ) : ℝ) ≤ (n : ℝ)) :
    let hN : 0 < m * r := Nat.mul_pos hm hr
    let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
      maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
    ∀ rhoLocal kappaLocal : Fin m → Fin m → ℝ,
    (∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv j.val i j *
            pivotInv j.val) ≤
        (r : ℝ) * rhoLocal i j * kappaLocal i j) →
    (∀ i j : Fin m, j.val < i.val → 0 ≤ rhoLocal i j) →
    (∀ i j : Fin m, j.val < i.val →
      rhoLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos) →
    (∀ i j : Fin m, j.val < i.val →
      kappaLocal i j ≤
        growthFactorEntry hN (blockMatrixFlatFin Ablk)
          (matrixStageHistoryGrowthMatrix
            hN hm hr Ablk pivotInv) hApos *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk)))) →
    (invDiagBound : Fin m → ℝ) →
    (stageInvDiagBound : ℕ → Fin m → ℝ) →
    IsBlockDiagDomCol m (fun i j => maxEntryNorm hr (Ablk i j)) invDiagBound →
    (∀ j : Fin m, invDiagBound j ≤ maxEntryNorm hr (Ablk j j)) →
    (∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j) →
    SchurStageActivePivotInvReciprocal
      stageInvDiagBound (fun k => maxEntryNorm hr (pivotInv k)) →
    (∀ k : ℕ, ∀ hk : k < m, ∀ i j : Fin m,
      k + 1 ≤ i.val → k + 1 ≤ j.val →
        maxEntryNorm hr
          (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩ *
            pivotInv k *
            schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j) ≤
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k i ⟨k, hk⟩) *
          maxEntryNorm hr (pivotInv k) *
          maxEntryNorm hr
            (schurStageMatrixBlock Ablk pivotInv k ⟨k, hk⟩ j)) →
    SchurStageActiveDiagLowerUpdate
      (fun k i j => maxEntryNorm hr
        (schurStageMatrixBlock Ablk pivotInv k i j))
      stageInvDiagBound
      (fun k => maxEntryNorm hr (pivotInv k)) →
    blockMaxNorm hm hr (lowerFromMatrixStages Ablk pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages Ablk pivotInv) ≤
      8 * (n : ℝ) *
        (maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) *
          maxEntryNormRect hN hN
            (nonsingInv (m * r) (blockMatrixFlatFin Ablk))) *
        maxEntryNormRect hN hN (blockMatrixFlatFin Ablk) := by
  dsimp only
  intro rhoLocal kappaLocal hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
    invDiagBound stageInvDiagBound hDom hDiagBound hInitInv hReciprocal
    hProduct hDiagUpdate
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin Ablk) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin Ablk) hdet
  have hRight :
      IsRightInverse (m * r) (blockMatrixFlatFin Ablk)
        (nonsingInv (m * r) (blockMatrixFlatFin Ablk)) :=
    (isInverse_nonsingInv_of_det_ne_zero
      (m * r) (blockMatrixFlatFin Ablk) hdet).2
  exact
    matrix_stage_history_product_from_source_lblock_budgets_exact_kappa_of_product_bound_diag_update_reciprocal
      hm hr Ablk pivotInv
      (nonsingInv (m * r) (blockMatrixFlatFin Ablk))
      hApos hRight n hNn rhoLocal kappaLocal
      hLocal hRhoLocal_nonneg hRhoLocal_le hKappaLocal_le
      invDiagBound stageInvDiagBound hDom hDiagBound hInitInv
      hReciprocal hProduct hDiagUpdate

end NumStability

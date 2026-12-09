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
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.DiagonalDominance
import ComputationalMathematics.Analysis.FirstOrder.FixedPrecision
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.StageBudgetRecurrence
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.FactorProduct.ProductBounds.PointRow
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.ModelErrorComparisons.Families
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.LURounding.FamilyErrorAnalysis
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.BlockSolve.Computation

/-!
# Backward-error endpoints

Canonical declaration owner created by the frozen B0004/R12 route map.
-/

namespace NumStability

open Filter Asymptotics
open scoped Topology

/--  for the actual conventional Implementation-1 solve.

The recursive factor computation and conventional solve are executed by the
uniform concrete endpoint. The only table-specific premise is
the source's `O(u)` comparison between the computed factor product and the
class value; the preceding row lemmas construct this comparison directly when
the printed class factor bounds apply. -/
theorem
    implementation1_family_from_partitioned_computation_and_product_transfer
    {ι : Type*} {l : Filter ι} (Uround : RoundoffFamily ι l)
    (fp : ι → FPModel) (hfp : ∀ t, (fp t).u = Uround.unit t)
    {m r q : ℕ} (hm : 0 < m) (hr : 0 < r)
    (c₁ c₂ c₃ dFact dn tableValue : ℝ)
    (A DeltaFact : ι → Matrix (Fin (m * r)) (Fin (m * r)) ℝ)
    (Lhat U : ι → Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (b : ι → Fin (m * r) → ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hδ : blockErrorDelta q ≤ dFact)
    (hθ : blockErrorTheta c₁ c₂ c₃ q ≤ dFact)
    (hdFact : dFact ≤ dn)
    (hdSolve : DHSUniformSolveCoefficient dFact m r ≤ dn)
    (hFactComputation : ∀ t,
      PartitionedLUComputationFirstOrder
        (Uround.unit t) c₁ c₂ c₃ q
        (maxEntryNorm (Nat.mul_pos hm hr) (A t))
        (maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin (Lhat t)))
        (maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin (U t)))
        (maxEntryNorm (Nat.mul_pos hm hr) (DeltaFact t))
        (A t) (DeltaFact t)
        (blockMatrixFlatFin (Lhat t)) (blockMatrixFlatFin (U t)))
    (hScalar : PartitionedLUScalarFamilyComputation
      Uround c₁ c₂ c₃ q
      (fun t => maxEntryNorm (Nat.mul_pos hm hr) (A t))
      (fun t => maxEntryNorm (Nat.mul_pos hm hr)
        (blockMatrixFlatFin (Lhat t)))
      (fun t => maxEntryNorm (Nat.mul_pos hm hr)
        (blockMatrixFlatFin (U t)))
      (fun t => maxEntryNorm (Nat.mul_pos hm hr) (DeltaFact t)))
    (hSmallProduct : ∀ t,
      (((m * r : ℕ) : ℝ) * Uround.unit t) ≤ 1 / 2)
    (hLdiag : ∀ t, ∀ i : Fin (m * r),
      blockMatrixFlatFin (Lhat t) i i ≠ 0)
    (hLower : ∀ t, ∀ i j : Fin (m * r), i.val < j.val →
      blockMatrixFlatFin (Lhat t) i j = 0)
    (hUUpper : ∀ t, ∀ i j : Fin m, j.val < i.val → U t i j = 0)
    (hDiag : ∀ t, ∀ i : Fin m, ∀ a : Fin r, U t i i a a ≠ 0)
    (hUpper : ∀ t, ∀ i : Fin m, ∀ a b' : Fin r,
      b'.val < a.val → U t i i a b' = 0)
    (hProductTransfer : FamilyLinearRemainderLe l Uround.unit
      (fun t => tableValue * maxEntryNorm (Nat.mul_pos hm hr) (A t))
      (fun t =>
        maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin (Lhat t)) *
          maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin (U t)))) :
    ∃ (DeltaL : ι → Matrix (Fin (m * r)) (Fin (m * r)) ℝ)
      (DeltaU : ι → Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ),
      (∀ t, blockMatrixFlatFin (Lhat t) * blockMatrixFlatFin (U t) =
        A t + DeltaFact t) ∧
      (∀ t,
        (A t +
            (DeltaFact t + DeltaL t * blockMatrixFlatFin (U t) +
              blockMatrixFlatFin (Lhat t) * blockMatrixFlatFin (DeltaU t) +
              DeltaL t * blockMatrixFlatFin (DeltaU t))) *
            blockMatrixRowsFlatFin
              (dhsBlockBackConventionalSolution (fp t) (U t)
                (dhsBlockForwardConventionalSolution (fp t) (Lhat t) (b t))) =
          (fun i (_k : Fin 1) => b t i)) ∧
      FamilyFirstOrderLe l Uround.unit
        (fun t => dn * Uround.unit t *
          ((1 + tableValue) * maxEntryNorm (Nat.mul_pos hm hr) (A t)))
        (fun t => maxEntryNorm (Nat.mul_pos hm hr) (DeltaFact t)) ∧
      FamilyFirstOrderLe l Uround.unit
        (fun t => dn * Uround.unit t *
          ((1 + tableValue) * maxEntryNorm (Nat.mul_pos hm hr) (A t)))
        (fun t => maxEntryNorm (Nat.mul_pos hm hr)
          (DeltaFact t + DeltaL t * blockMatrixFlatFin (U t) +
            blockMatrixFlatFin (Lhat t) * blockMatrixFlatFin (DeltaU t) +
            DeltaL t * blockMatrixFlatFin (DeltaU t))) ∧
      FamilyFirstOrderLe l Uround.unit
        (fun t => dn * Uround.unit t *
          ((1 + tableValue) * maxEntryNorm (Nat.mul_pos hm hr) (A t)))
        (fun t => max
          (maxEntryNorm (Nat.mul_pos hm hr) (DeltaFact t))
          (maxEntryNorm (Nat.mul_pos hm hr)
            (DeltaFact t + DeltaL t * blockMatrixFlatFin (U t) +
              blockMatrixFlatFin (Lhat t) * blockMatrixFlatFin (DeltaU t) +
              DeltaL t * blockMatrixFlatFin (DeltaU t)))) := by
  rcases
      implementation1_family_from_partitioned_computation_and_conventional_recursive_solve
        Uround fp hfp hm hr c₁ c₂ c₃ dFact dn A DeltaFact Lhat U b
        hc₁ hc₂ hc₃ hδ hθ hdFact hdSolve hFactComputation hScalar
        hSmallProduct hLdiag hLower hUUpper hDiag hUpper with
    ⟨_DeltaDiag, DeltaL, DeltaU, _hDeltaDiag, _hDeltaL, _hDiagonal,
      hFactSpec, _hForwardEquation, _hBackEquation, hSolveEquation,
      hFactBound, hSolveBound, _hMaxBound⟩
  have hdFact0 : 0 ≤ dFact :=
    le_trans (blockErrorDelta_nonneg q) hδ
  have hdn0 : 0 ≤ dn := le_trans hdFact0 hdFact
  have hTableFact := family_actual_maxEntry
    Uround (Nat.mul_pos hm hr) dn tableValue A
    (fun t => blockMatrixFlatFin (Lhat t))
    (fun t => blockMatrixFlatFin (U t)) DeltaFact hdn0
    hFactBound hProductTransfer
  let DeltaSolve : ι → Matrix (Fin (m * r)) (Fin (m * r)) ℝ := fun t =>
    DeltaFact t + DeltaL t * blockMatrixFlatFin (U t) +
      blockMatrixFlatFin (Lhat t) * blockMatrixFlatFin (DeltaU t) +
      DeltaL t * blockMatrixFlatFin (DeltaU t)
  have hTableSolve : FamilyFirstOrderLe l Uround.unit
      (fun t => dn * Uround.unit t *
        ((1 + tableValue) * maxEntryNorm (Nat.mul_pos hm hr) (A t)))
      (fun t => maxEntryNorm (Nat.mul_pos hm hr) (DeltaSolve t)) := by
    exact family_actual_maxEntry
      Uround (Nat.mul_pos hm hr) dn tableValue A
      (fun t => blockMatrixFlatFin (Lhat t))
      (fun t => blockMatrixFlatFin (U t)) DeltaSolve hdn0
      (by simpa only [DeltaSolve] using hSolveBound) hProductTransfer
  have hTableMax := FamilyFirstOrderLe.combineMax hTableFact hTableSolve
  refine ⟨DeltaL, DeltaU, hFactSpec.equation, hSolveEquation,
    hTableFact, ?_, ?_⟩
  · simpa only [DeltaSolve] using hTableSolve
  · exact (hTableMax.mono_leading (fun _ => (max_self _).le)).mono_value
      (fun _ => le_rfl)



/--
    generic scalar bridge from a product bound to the first-order backward-error
    quantity tabulated in the table.

    If has supplied
    `err ≤ c_n u (‖A‖ + ‖L‖‖U‖) + O(u^2)` and a matrix class has supplied
    `‖L‖‖U‖ ≤ tableValue * ‖A‖`, then the table entry gives the corresponding
    first-order bound with leading term
    `c_n u ((1 + tableValue) * ‖A‖)`.  The source's `c_n` absorbs dimension-only
    polynomial factors; this theorem keeps the exact scalar leading term visible
    instead of hiding it in prose. -/
theorem backward_error_from_product_bound
    (err u c_n normA normLU tableValue : ℝ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hErr : FirstOrderLe u (c_n * u * (normA + normLU)) err)
    (hLU : normLU ≤ tableValue * normA) :
    FirstOrderLe u (c_n * u * ((1 + tableValue) * normA)) err := by
  refine hErr.mono_leading ?_
  have hinside : normA + normLU ≤ (1 + tableValue) * normA := by
    nlinarith
  have hcoef : 0 ≤ c_n * u := mul_nonneg hc hu
  exact mul_le_mul_of_nonneg_left hinside hcoef

/--
    column block-diagonal-dominance row.

    From a -style first-order backward-error premise and the
    source product premises `‖L‖ ≤ m`, `‖U‖ ≤ m^2 ‖A‖`, the table's visible
    leading term is `c_n u (1 + m^3) ‖A‖`.  The Schur-stage proof of those
    product premises remains separate. -/
theorem col_bdd_backward_error
    (err u c_n normA normL normU : ℝ) (m : ℕ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n) (hU : 0 ≤ normU)
    (hErr : FirstOrderLe u (c_n * u * (normA + normL * normU)) err)
    (hNormL : normL ≤ (m : ℝ))
    (hNormU : normU ≤ (m : ℝ) ^ 2 * normA) :
    FirstOrderLe u (c_n * u * ((1 + (m : ℝ) ^ 3) * normA)) err := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hLU : normL * normU ≤ (m : ℝ) ^ 3 * normA := by
    calc
      normL * normU ≤ (m : ℝ) * normU :=
        mul_le_mul_of_nonneg_right hNormL hU
      _ ≤ (m : ℝ) * ((m : ℝ) ^ 2 * normA) :=
        mul_le_mul_of_nonneg_left hNormU hm
      _ = (m : ℝ) ^ 3 * normA := by ring
  exact backward_error_from_product_bound
    err u c_n normA (normL * normU) ((m : ℝ) ^ 3) hu hc hErr hLU

/--
    point column-diagonal-dominance row.

    From the source product premises `‖L‖ ≤ 1`, `‖U‖ ≤ 2 ‖A‖`, the table's
    first-order leading term is `c_n u (3 ‖A‖)`. -/
theorem point_col_bdd_backward_error
    (err u c_n normA normL normU : ℝ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hU : 0 ≤ normU)
    (hErr : FirstOrderLe u (c_n * u * (normA + normL * normU)) err)
    (hNormL : normL ≤ 1)
    (hNormU : normU ≤ 2 * normA) :
    FirstOrderLe u (c_n * u * ((1 + 2) * normA)) err := by
  have hLU : normL * normU ≤ 2 * normA := by
    have hmul := mul_le_mul hNormL hNormU hU (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  exact backward_error_from_product_bound
    err u c_n normA (normL * normU) 2 hu hc hErr hLU

/--
    point row-diagonal-dominance row, via.

    This keeps the / product premises explicit through the
    growth-factor hypotheses used by `point_row_from_growth`. -/
theorem point_row_backward_error_from_growth
    (err u c_n normA normL normU rho kappa : ℝ) (n : ℕ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hU : 0 ≤ normU) (hA : 0 ≤ normA)
    (hRho_nonneg : 0 ≤ rho) (hRho_le_two : rho ≤ 2)
    (hKappa : 0 ≤ kappa)
    (hErr : FirstOrderLe u (c_n * u * (normA + normL * normU)) err)
    (hNormL : normL ≤ (n : ℝ) * rho ^ 2 * kappa)
    (hNormU : normU ≤ rho * normA) :
    FirstOrderLe u
      (c_n * u * ((1 + 8 * (n : ℝ) * kappa) * normA)) err := by
  have hLU :=
    point_row_from_growth
      normL normU normA rho kappa n hU hA hRho_nonneg hRho_le_two hKappa
      hNormL hNormU
  exact backward_error_from_product_bound
    err u c_n normA (normL * normU) (8 * (n : ℝ) * kappa) hu hc hErr hLU

/--
    arbitrary-matrix row, via.

    The printed table records the factor `ρ_n^3 κ(A)` and absorbs
    dimension-only polynomial factors into `c_n`.  This scalar wrapper keeps the
    exact dimension factor visible in the leading term:
    `c_n u (1 + n ρ_n^3 κ(A)) ‖A‖`.  Deriving the growth-factor and
    condition-number premises remains the separate /
    obligation. -/
theorem arbitrary_backward_error_from_growth
    (err u c_n normA normL normU rho kappa : ℝ) (n : ℕ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hU : 0 ≤ normU) (hRho_nonneg : 0 ≤ rho) (hKappa : 0 ≤ kappa)
    (hErr : FirstOrderLe u (c_n * u * (normA + normL * normU)) err)
    (hNormL : normL ≤ (n : ℝ) * rho ^ 2 * kappa)
    (hNormU : normU ≤ rho * normA) :
    FirstOrderLe u
      (c_n * u * ((1 + (n : ℝ) * rho ^ 3 * kappa) * normA)) err := by
  have hLU :
      normL * normU ≤ (n : ℝ) * rho ^ 3 * kappa * normA :=
    blockLUBudgetBlock_lu_normLU_bound_general
      normL normU normA rho kappa n hU hRho_nonneg hKappa hNormL hNormU
  exact backward_error_from_product_bound
    err u c_n normA (normL * normU) ((n : ℝ) * rho ^ 3 * kappa)
    hu hc hErr hLU

/--
    block row-diagonal-dominance row, via the same growth-factor route as the
    arbitrary-matrix row.

    The source discussion notes that row block diagonal dominance does not
    control `‖L‖`; the row therefore inherits the general product
    mechanism.  As above, the theorem keeps the exact dimension factor visible
    instead of hiding it in the table's dimension-dependent constant. -/
theorem block_row_bdd_backward_error_from_growth
    (err u c_n normA normL normU rho kappa : ℝ) (n : ℕ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hU : 0 ≤ normU) (hRho_nonneg : 0 ≤ rho) (hKappa : 0 ≤ kappa)
    (hErr : FirstOrderLe u (c_n * u * (normA + normL * normU)) err)
    (hNormL : normL ≤ (n : ℝ) * rho ^ 2 * kappa)
    (hNormU : normU ≤ rho * normA) :
    FirstOrderLe u
      (c_n * u * ((1 + (n : ℝ) * rho ^ 3 * kappa) * normA)) err :=
  arbitrary_backward_error_from_growth
    err u c_n normA normL normU rho kappa n hu hc hU hRho_nonneg hKappa hErr
    hNormL hNormU

/--
    SPD row, via.

    From the source SPD product premises
    `‖L‖₂ ≤ 1 + m κ₂(A)^{1/2}` and `‖U‖₂ ≤ √m ‖A‖₂`, the table's first-order
    leading term is
    `c_n u (1 + √m(1 + m κ₂(A)^{1/2})) ‖A‖₂`. -/
theorem spd_backward_error
    (err u c_n normA2 normL2 normU2 kappa2 : ℝ) (m : ℕ)
    (hu : 0 ≤ u) (hc : 0 ≤ c_n)
    (hU : 0 ≤ normU2)
    (hErr : FirstOrderLe u (c_n * u * (normA2 + normL2 * normU2)) err)
    (hNormL : normL2 ≤ 1 + (m : ℝ) * Real.sqrt kappa2)
    (hNormU : normU2 ≤ Real.sqrt (m : ℝ) * normA2) :
    FirstOrderLe u
      (c_n * u *
        ((1 + Real.sqrt (m : ℝ) * (1 + (m : ℝ) * Real.sqrt kappa2)) *
          normA2)) err := by
  have hLbound_nonneg : 0 ≤ 1 + (m : ℝ) * Real.sqrt kappa2 := by
    linarith [mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg kappa2)]
  have hLU : normL2 * normU2 ≤
      Real.sqrt (m : ℝ) * (1 + (m : ℝ) * Real.sqrt kappa2) * normA2 := by
    have hmul := mul_le_mul hNormL hNormU hU hLbound_nonneg
    calc
      normL2 * normU2
          ≤ (1 + (m : ℝ) * Real.sqrt kappa2) *
              (Real.sqrt (m : ℝ) * normA2) := hmul
      _ = Real.sqrt (m : ℝ) * (1 + (m : ℝ) * Real.sqrt kappa2) * normA2 := by
        ring
  exact backward_error_from_product_bound
    err u c_n normA2 (normL2 * normU2)
      (Real.sqrt (m : ℝ) * (1 + (m : ℝ) * Real.sqrt kappa2)) hu hc hErr hLU

end NumStability

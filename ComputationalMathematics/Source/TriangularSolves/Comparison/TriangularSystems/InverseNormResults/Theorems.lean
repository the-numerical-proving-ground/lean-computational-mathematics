-- ComputationalMathematics/Source/TriangularSolves/Comparison/TriangularSystems/InverseNormResults/Theorems.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Split component of a mixed/multi-destination owner.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.Triangular
import ComputationalMathematics.Algorithms.MMatrix
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.ArbitraryOrder
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ResidualBounds.GlobalEnvelopeCounterexample.All
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ConditionNumbers
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ForwardErrorKernels
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.MonomialAndSVDScaling
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ExactComponentwiseSensitivity
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.SharpForwardError
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ExecutorBounds.FanInExecutor.Executor
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.CorrectedCondition.RowDominance
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.Entrywise.Basic
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.NoGuardSubstitution.Aliases
import ComputationalMathematics.Source.TriangularSolves.Comparison.ComparisonMatrixWitness.RatioWitness
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.UnitTriangularSubstitution.Bound
import ComputationalMathematics.Source.TriangularSolves.Comparison.MMatrixSubstitution.Comparison
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.InverseNormBounds.ZInverse
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.ComparisonInverseBounds.VectorBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.DiagonalScaling.Bounds
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.SingleEntrySingularity.RankOne
import ComputationalMathematics.Source.TriangularSolves.Conditioning.KahanSingularValues.KahanMatrix
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.BackwardErrorAnalysis.Core
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBounds
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.NormBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsLower
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsUpper
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.AllOrdersEnvelope
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.Factors
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.ResidualForwardBounds

/-!
# Theorems

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


--
--
-- entry points for, "Triangular Systems".
-- The detailed proofs remain in the focused triangular-system modules; this
-- file provides stable analysis labels and light wrappers around those results.















namespace NumStability

open scoped BigOperators

/-! ## Backward Error Analysis -/

















































































































/-! ## Forward Error Analysis -/


/-! ## Bounds for the Inverse -/

















































































































































































































































private lemma WMatrix_offdiag_nonpos (n : ℕ)
    (U : Fin n → Fin n → ℝ) :
    ∀ i j : Fin n, i.val < j.val → upperComparisonEnvelope n U i j ≤ 0 := by
  intro i j hij
  rw [WMatrix_strictUpper n U hij]
  exact neg_nonpos.mpr (rowMaxStrictUpper_nonneg n U i)


private lemma ZMatrix_upper (n : ℕ) (α β : ℝ) :
    ∀ i j : Fin n, j.val < i.val → scaledUpperStressMatrix n α β i j = 0 := by
  intro i j hij
  have hneq : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hnotlt : ¬ i.val < j.val := by omega
  simp [scaledUpperStressMatrix, stressUpper, hneq, hnotlt]


private lemma ZInvFormula_upper (n : ℕ) (α β : ℝ) :
    ∀ i j : Fin n, j.val < i.val → ZInvFormula n α β i j = 0 := by
  intro i j hij
  have hneq : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hnotlt : ¬ i.val < j.val := by omega
  simp [ZInvFormula, stressUpperInvFormula, hneq, hnotlt]


private lemma ZInvFormula_diag (n : ℕ) (α β : ℝ) (i : Fin n) :
    ZInvFormula n α β i i = 1 / α := by
  simp [ZInvFormula, stressUpperInvFormula]


/-- middle inverse-chain step `M(U)⁻¹ ≤ W(U)⁻¹`. -/
theorem comparisonInv_le_WInv (n : ℕ)
    (U M_inv W_inv : Fin n → Fin n → ℝ)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv) :
    ∀ i j : Fin n, M_inv i j ≤ W_inv i j := by
  have hM_ut : ∀ i j : Fin n, j.val < i.val → comparisonMatrix n U i j = 0 := by
    intro i j hij
    unfold comparisonMatrix
    simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij]
  have hM_diag_pos : ∀ i : Fin n, 0 < comparisonMatrix n U i i := by
    intro i
    simp [comparisonMatrix, hU_diag i]
  have hM_offdiag : ∀ i j : Fin n, i.val < j.val → comparisonMatrix n U i j ≤ 0 := by
    intro i j hij
    simp [comparisonMatrix, show i ≠ j from Fin.ne_of_val_ne (by omega)]
  have hM_LInv := linearSystemIsLeftInverse_of_isRightInverse hM_RInv
  have hM_inv_ut :=
    inv_upper_tri n (comparisonMatrix n U) M_inv hM_ut
      (fun i => ne_of_gt (hM_diag_pos i)) hM_LInv
  have hM_nonneg :=
    upper_tri_mmatrix_inv_nonneg n (comparisonMatrix n U) M_inv
      hM_ut hM_diag_pos hM_offdiag hM_RInv hM_inv_ut
  have hW_diag_pos : ∀ i : Fin n, 0 < upperComparisonEnvelope n U i i := by
    intro i
    rw [WMatrix_diag]
    exact abs_pos.mpr (hU_diag i)
  have hW_LInv := linearSystemIsLeftInverse_of_isRightInverse hW_RInv
  have hW_inv_ut :=
    inv_upper_tri n (upperComparisonEnvelope n U) W_inv
      (WMatrix_upper n U)
      (fun i => ne_of_gt (hW_diag_pos i)) hW_LInv
  have hW_nonneg :=
    upper_tri_mmatrix_inv_nonneg n (upperComparisonEnvelope n U) W_inv
      (WMatrix_upper n U) hW_diag_pos
      (WMatrix_offdiag_nonpos n U) hW_RInv hW_inv_ut
  suffices h :
      ∀ (d : ℕ), ∀ i j : Fin n, j.val - i.val ≤ d → i.val ≤ j.val →
        M_inv i j ≤ W_inv i j from
    fun i j => by
      by_cases hij : i.val ≤ j.val
      · exact h (j.val - i.val) i j (le_refl _) hij
      · push_neg at hij
        rw [hM_inv_ut i j (by omega), hW_inv_ut i j (by omega)]
  intro d
  induction d with
  | zero =>
      intro i j hdiff hij
      have heq : i = j := Fin.ext (by omega)
      subst heq
      have hM_diag :
          M_inv i i = 1 / |U i i| := by
        simpa [comparisonMatrix] using
          inv_diag_entry n (comparisonMatrix n U) M_inv
            hM_ut (fun k => ne_of_gt (hM_diag_pos k)) hM_LInv hM_inv_ut i
      have hW_diag :
          W_inv i i = 1 / |U i i| := by
        simpa [upperComparisonEnvelope] using
          inv_diag_entry n (upperComparisonEnvelope n U) W_inv
            (WMatrix_upper n U)
            (fun k => ne_of_gt (hW_diag_pos k)) hW_LInv hW_inv_ut i
      rw [hM_diag, hW_diag]
  | succ d ih =>
      intro i j hdiff hij
      by_cases heq : i.val = j.val
      · exact ih i j (by omega) (by omega)
      · have hij' : i.val < j.val := by omega
        have hUii_pos : 0 < |U i i| := abs_pos.mpr (hU_diag i)
        have hrec_M :=
          inv_recurrence n (comparisonMatrix n U) M_inv hM_ut
            (fun k => ne_of_gt (hM_diag_pos k)) hM_RInv hM_inv_ut i j hij'
        have hrec_W :=
          inv_recurrence n (upperComparisonEnvelope n U) W_inv
            (WMatrix_upper n U)
            (fun k => ne_of_gt (hW_diag_pos k)) hW_RInv hW_inv_ut i j hij'
        have hM_prod :
            |U i i| * M_inv i j =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                |U i k| * M_inv k j := by
          have hsum_rw :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  comparisonMatrix n U i k * M_inv k j =
                -(∑ k ∈ Finset.univ.filter
                    (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                    |U i k| * M_inv k j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [comparisonMatrix, show i ≠ k from Fin.ne_of_val_ne (by omega)]
          have hM_ii : comparisonMatrix n U i i = |U i i| := by
            simp [comparisonMatrix]
          rw [hM_ii] at hrec_M
          rw [hsum_rw] at hrec_M
          linarith
        have hW_prod :
            |U i i| * W_inv i j =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                rowMaxStrictUpper n U i * W_inv k j := by
          have hsum_rw :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  upperComparisonEnvelope n U i k * W_inv k j =
                -(∑ k ∈ Finset.univ.filter
                    (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                    rowMaxStrictUpper n U i * W_inv k j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [WMatrix_strictUpper n U hk.1]
            ring
          rw [WMatrix_diag] at hrec_W
          rw [hsum_rw] at hrec_W
          linarith
        have hsum_le :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                |U i k| * M_inv k j ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                rowMaxStrictUpper n U i * W_inv k j := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hrow_le :
              |U i k| * M_inv k j ≤
                rowMaxStrictUpper n U i * M_inv k j :=
            mul_le_mul_of_nonneg_right
              (abs_le_rowMaxStrictUpper n U i k hk.1)
              (hM_nonneg k j)
          have hih :
              rowMaxStrictUpper n U i * M_inv k j ≤
                rowMaxStrictUpper n U i * W_inv k j :=
            mul_le_mul_of_nonneg_left
              (ih k j (by omega) (by omega))
              (rowMaxStrictUpper_nonneg n U i)
          exact hrow_le.trans hih
        calc
          M_inv i j =
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  |U i k| * M_inv k j) / |U i i| := by
              rw [← hM_prod]
              field_simp [ne_of_gt hUii_pos]
          _ ≤
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  rowMaxStrictUpper n U i * W_inv k j) / |U i i| :=
                div_le_div_of_nonneg_right hsum_le (le_of_lt hUii_pos)
          _ = W_inv i j := by
              rw [← hW_prod]
              field_simp [ne_of_gt hUii_pos]


/-- last middle inverse-chain step `W(U)⁻¹ ≤ Z(U)⁻¹`. -/
theorem WInv_le_ZInvFormula (n : ℕ)
    (U W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv) :
    ∀ i j : Fin n, W_inv i j ≤ ZInvFormula n α β i j := by
  have hW_diag_pos : ∀ i : Fin n, 0 < upperComparisonEnvelope n U i i := by
    intro i
    rw [WMatrix_diag]
    exact abs_pos.mpr (hU_diag i)
  have hW_LInv := linearSystemIsLeftInverse_of_isRightInverse hW_RInv
  have hW_inv_ut :=
    inv_upper_tri n (upperComparisonEnvelope n U) W_inv
      (WMatrix_upper n U)
      (fun i => ne_of_gt (hW_diag_pos i)) hW_LInv
  have hW_nonneg :=
    upper_tri_mmatrix_inv_nonneg n (upperComparisonEnvelope n U) W_inv
      (WMatrix_upper n U) hW_diag_pos
      (WMatrix_offdiag_nonpos n U) hW_RInv hW_inv_ut
  have hZ_RInv := ZInvFormula_isRightInverse n α β (ne_of_gt hα)
  suffices h :
      ∀ (d : ℕ), ∀ i j : Fin n, j.val - i.val ≤ d → i.val ≤ j.val →
        W_inv i j ≤ ZInvFormula n α β i j from
    fun i j => by
      by_cases hij : i.val ≤ j.val
      · exact h (j.val - i.val) i j (le_refl _) hij
      · push_neg at hij
        rw [hW_inv_ut i j (by omega), ZInvFormula_upper n α β i j (by omega)]
  intro d
  induction d with
  | zero =>
      intro i j hdiff hij
      have heq : i = j := Fin.ext (by omega)
      subst heq
      have hW_diag :
          W_inv i i = 1 / |U i i| := by
        simpa [upperComparisonEnvelope] using
          inv_diag_entry n (upperComparisonEnvelope n U) W_inv
            (WMatrix_upper n U)
            (fun k => ne_of_gt (hW_diag_pos k)) hW_LInv hW_inv_ut i
      have hdiag_le : 1 / |U i i| ≤ 1 / α := by
        exact one_div_le_one_div_of_le hα (hα_le_diag i)
      rw [hW_diag, ZInvFormula_diag]
      exact hdiag_le
  | succ d ih =>
      intro i j hdiff hij
      by_cases heq : i.val = j.val
      · exact ih i j (by omega) (by omega)
      · have hij' : i.val < j.val := by omega
        have hUii_pos : 0 < |U i i| := abs_pos.mpr (hU_diag i)
        have hrec_W :=
          inv_recurrence n (upperComparisonEnvelope n U) W_inv
            (WMatrix_upper n U)
            (fun k => ne_of_gt (hW_diag_pos k)) hW_RInv hW_inv_ut i j hij'
        have hZ_prod :
            α * ZInvFormula n α β i j =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                (α * β) * ZInvFormula n α β k j := by
          have hZ_diag_pos : ∀ i : Fin n, 0 < scaledUpperStressMatrix n α β i i := by
            intro k
            simpa [scaledUpperStressMatrix, stressUpper] using hα
          have hrec_Z :=
            inv_recurrence n (scaledUpperStressMatrix n α β) (ZInvFormula n α β)
              (ZMatrix_upper n α β)
              (fun k => ne_of_gt (hZ_diag_pos k)) hZ_RInv
              (ZInvFormula_upper n α β) i j hij'
          have hsum_rw :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  scaledUpperStressMatrix n α β i k * ZInvFormula n α β k j =
                -(∑ k ∈ Finset.univ.filter
                    (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                    (α * β) * ZInvFormula n α β k j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hneq : i ≠ k := Fin.ne_of_val_ne (by omega)
            simp [scaledUpperStressMatrix, stressUpper, hneq, hk.1]
          have hZ_ii : scaledUpperStressMatrix n α β i i = α := by
            simp [scaledUpperStressMatrix, stressUpper]
          rw [hZ_ii] at hrec_Z
          rw [hsum_rw] at hrec_Z
          linarith
        have hW_prod :
            |U i i| * W_inv i j =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                rowMaxStrictUpper n U i * W_inv k j := by
          have hsum_rw :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  upperComparisonEnvelope n U i k * W_inv k j =
                -(∑ k ∈ Finset.univ.filter
                    (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                    rowMaxStrictUpper n U i * W_inv k j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [WMatrix_strictUpper n U hk.1]
            ring
          rw [WMatrix_diag] at hrec_W
          rw [hsum_rw] at hrec_W
          linarith
        have hsum_le :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                rowMaxStrictUpper n U i * W_inv k j ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                (β * |U i i|) * ZInvFormula n α β k j := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hrow_le :
              rowMaxStrictUpper n U i * W_inv k j ≤
                (β * |U i i|) * W_inv k j :=
            mul_le_mul_of_nonneg_right
              (rowMaxStrictUpper_le_beta_mul_diag n U hβ hβ_bound i)
              (hW_nonneg k j)
          have hih :
              (β * |U i i|) * W_inv k j ≤
                (β * |U i i|) * ZInvFormula n α β k j :=
            mul_le_mul_of_nonneg_left
              (ih k j (by omega) (by omega))
              (mul_nonneg hβ (abs_nonneg _))
          exact hrow_le.trans hih
        have hZ_beta_sum :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                β * ZInvFormula n α β k j =
              ZInvFormula n α β i j := by
          have hsum_factor :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  (α * β) * ZInvFormula n α β k j =
                α *
                  (∑ k ∈ Finset.univ.filter
                      (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                      β * ZInvFormula n α β k j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _hk
            ring
          calc
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                β * ZInvFormula n α β k j
                =
              (α *
                (∑ k ∈ Finset.univ.filter
                    (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                    β * ZInvFormula n α β k j)) / α := by
                  field_simp [ne_of_gt hα]
            _ =
              (α * ZInvFormula n α β i j) / α := by
                rw [← hsum_factor, hZ_prod]
            _ = ZInvFormula n α β i j := by
                field_simp [ne_of_gt hα]
        calc
          W_inv i j =
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  rowMaxStrictUpper n U i * W_inv k j) / |U i i| := by
              rw [← hW_prod]
              field_simp [ne_of_gt hUii_pos]
          _ ≤
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                  (β * |U i i|) * ZInvFormula n α β k j) / |U i i| :=
                div_le_div_of_nonneg_right hsum_le (le_of_lt hUii_pos)
          _ =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ j.val),
                β * ZInvFormula n α β k j := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro k hk
              field_simp [ne_of_gt hUii_pos]
          _ = ZInvFormula n α β i j := hZ_beta_sum


private theorem comparisonInv_nonneg (n : ℕ)
    (U M_inv : Fin n → Fin n → ℝ)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv) :
    ∀ i j : Fin n, 0 ≤ M_inv i j := by
  have hM_ut : ∀ i j : Fin n, j.val < i.val → comparisonMatrix n U i j = 0 := by
    intro i j hij
    unfold comparisonMatrix
    simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij]
  have hM_diag_pos : ∀ i : Fin n, 0 < comparisonMatrix n U i i := by
    intro i
    simp [comparisonMatrix, hU_diag i]
  have hM_offdiag : ∀ i j : Fin n, i.val < j.val → comparisonMatrix n U i j ≤ 0 := by
    intro i j hij
    simp [comparisonMatrix, show i ≠ j from Fin.ne_of_val_ne (by omega)]
  have hM_LInv := linearSystemIsLeftInverse_of_isRightInverse hM_RInv
  have hM_inv_ut :=
    inv_upper_tri n (comparisonMatrix n U) M_inv hM_ut
      (fun i => ne_of_gt (hM_diag_pos i)) hM_LInv
  exact upper_tri_mmatrix_inv_nonneg n (comparisonMatrix n U) M_inv
    hM_ut hM_diag_pos hM_offdiag hM_RInv hM_inv_ut


private theorem WInv_nonneg (n : ℕ)
    (U W_inv : Fin n → Fin n → ℝ)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv) :
    ∀ i j : Fin n, 0 ≤ W_inv i j := by
  have hW_diag_pos : ∀ i : Fin n, 0 < upperComparisonEnvelope n U i i := by
    intro i
    rw [WMatrix_diag]
    exact abs_pos.mpr (hU_diag i)
  have hW_LInv := linearSystemIsLeftInverse_of_isRightInverse hW_RInv
  have hW_inv_ut :=
    inv_upper_tri n (upperComparisonEnvelope n U) W_inv
      (WMatrix_upper n U)
      (fun i => ne_of_gt (hW_diag_pos i)) hW_LInv
  exact upper_tri_mmatrix_inv_nonneg n (upperComparisonEnvelope n U) W_inv
    (WMatrix_upper n U) hW_diag_pos
    (WMatrix_offdiag_nonpos n U) hW_RInv hW_inv_ut


private theorem infNorm_le_of_abs_le_nonneg {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j)
    (hAB : ∀ i j : Fin n, |A i j| ≤ B i j) :
    infNorm A ≤ infNorm B := by
  apply infNorm_le_of_row_sum_le
  · intro i
    calc
      ∑ j : Fin n, |A i j| ≤ ∑ j : Fin n, B i j := by
        apply Finset.sum_le_sum
        intro j _hj
        exact hAB i j
      _ = ∑ j : Fin n, |B i j| := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact (abs_of_nonneg (hB_nonneg i j)).symm
      _ ≤ infNorm B := row_sum_le_infNorm B i
  · exact infNorm_nonneg B


private theorem oneNorm_le_of_abs_le_nonneg {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j)
    (hAB : ∀ i j : Fin n, |A i j| ≤ B i j) :
    oneNorm A ≤ oneNorm B := by
  apply oneNorm_le_of_col_sum_le
  · intro j
    calc
      ∑ i : Fin n, |A i j| ≤ ∑ i : Fin n, B i j := by
        apply Finset.sum_le_sum
        intro i _hi
        exact hAB i j
      _ = ∑ i : Fin n, |B i j| := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact (abs_of_nonneg (hB_nonneg i j)).symm
      _ ≤ oneNorm B := col_sum_le_oneNorm B j
  · exact oneNorm_nonneg B


private theorem infNorm_le_of_nonneg_le {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j)
    (hAB : ∀ i j : Fin n, A i j ≤ B i j) :
    infNorm A ≤ infNorm B := by
  apply infNorm_le_of_abs_le_nonneg A B hB_nonneg
  intro i j
  rw [abs_of_nonneg (hA_nonneg i j)]
  exact hAB i j


private theorem oneNorm_le_of_nonneg_le {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j)
    (hAB : ∀ i j : Fin n, A i j ≤ B i j) :
    oneNorm A ≤ oneNorm B := by
  apply oneNorm_le_of_abs_le_nonneg A B hB_nonneg
  intro i j
  rw [abs_of_nonneg (hA_nonneg i j)]
  exact hAB i j


private theorem opNorm2_le_of_abs_le {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hAB : ∀ i j : Fin n, |A i j| ≤ B i j) :
    complexMatrixOp2 (realRectToCMatrix A) ≤
      complexMatrixOp2 (realRectToCMatrix B) := by
  have hB_rect :
      rectOpNorm2Le B (complexMatrixOp2 (realRectToCMatrix B)) :=
    rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le B le_rfl
  have hA_rect :
      rectOpNorm2Le A (complexMatrixOp2 (realRectToCMatrix B)) :=
    rectOpNorm2Le_of_abs_entry_le hAB hB_rect
  exact complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le A
    (complexMatrixOp2_nonneg (realRectToCMatrix B)) hA_rect


private theorem opNorm2_le_of_nonneg_le {n : ℕ}
    (A B : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hAB : ∀ i j : Fin n, A i j ≤ B i j) :
    complexMatrixOp2 (realRectToCMatrix A) ≤
      complexMatrixOp2 (realRectToCMatrix B) := by
  apply opNorm2_le_of_abs_le A B
  intro i j
  rw [abs_of_nonneg (hA_nonneg i j)]
  exact hAB i j


private theorem nonneg_real_matrix_absVec_mul_norm {n : ℕ}
    (A : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (z : CVec n) (i : Fin n) :
    ‖complexMatrixVecMul (realRectToCMatrix A) (complexAbsVec z) i‖ =
      ∑ j : Fin n, A i j * ‖z j‖ := by
  have hA_abs_eq : absMatrixRect A = A := by
    ext i j
    simp [absMatrixRect, hA_nonneg i j]
  have hA_abs :
      complexAbsMatrix (realRectToCMatrix A) = realRectToCMatrix A := by
    simpa [hA_abs_eq] using (realRectToCMatrix_absMatrixRect A).symm
  calc
    ‖complexMatrixVecMul (realRectToCMatrix A) (complexAbsVec z) i‖
        = ‖complexMatrixVecMul (complexAbsMatrix (realRectToCMatrix A))
            (complexAbsVec z) i‖ := by
              rw [hA_abs]
    _ = ∑ j : Fin n, ‖realRectToCMatrix A i j‖ * ‖z j‖ := by
          exact
            complexMatrixVecMul_absMatrix_absVec_norm_apply
              (realRectToCMatrix A) z i
    _ = ∑ j : Fin n, A i j * ‖z j‖ := by
          apply Finset.sum_congr rfl
          intro j _hj
          simp [realRectToCMatrix, hA_nonneg i j]


private theorem absolute_norm_vec_le_of_nonneg_le {n : ℕ}
    {ν : CVec n → ℝ} (hν : IsComplexVectorNorm ν)
    (habs : IsAbsoluteComplexVectorNorm ν)
    (A B : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j)
    (hAB : ∀ i j : Fin n, A i j ≤ B i j) (z : CVec n) :
    ν (complexMatrixVecMul (realRectToCMatrix A) (complexAbsVec z)) ≤
      ν (complexMatrixVecMul (realRectToCMatrix B) (complexAbsVec z)) := by
  have hmono : IsMonotoneComplexVectorNorm ν :=
    (absolute_norm_iff_monotone_norm hν).mp habs
  apply hmono
  intro i
  calc
    ‖complexMatrixVecMul (realRectToCMatrix A) (complexAbsVec z) i‖
        = ∑ j : Fin n, A i j * ‖z j‖ :=
          nonneg_real_matrix_absVec_mul_norm A hA_nonneg z i
    _ ≤ ∑ j : Fin n, B i j * ‖z j‖ := by
          apply Finset.sum_le_sum
          intro j _hj
          exact mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg (z j))
    _ = ‖complexMatrixVecMul (realRectToCMatrix B) (complexAbsVec z) i‖ := by
          symm
          exact nonneg_real_matrix_absVec_mul_norm B hB_nonneg z i


/-- `∞`-norm chain induced by the entrywise inverse chain. -/
theorem infNorm_chain (n : ℕ)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    infNorm U_inv ≤ infNorm M_inv ∧
      infNorm M_inv ≤ infNorm W_inv ∧
      infNorm W_inv ≤ infNorm (ZInvFormula n α β) := by
  have hM_nonneg :=
    comparisonInv_nonneg n U M_inv hUT hU_diag hM_RInv
  have hW_nonneg :=
    WInv_nonneg n U W_inv hU_diag hW_RInv
  have hZ_nonneg := ZInvFormula_nonneg n hα hβ
  have hUM :
      infNorm U_inv ≤ infNorm M_inv :=
    infNorm_le_of_abs_le_nonneg U_inv M_inv hM_nonneg
      (abs_inv_le_comparison_inv n U U_inv M_inv
        hUT hU_diag hInv hM_RInv
        (inv_upper_tri n (comparisonMatrix n U) M_inv
          (by
            intro i j hij
            unfold comparisonMatrix
            simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij])
          (by
            intro i
            simp [comparisonMatrix, hU_diag i])
          (linearSystemIsLeftInverse_of_isRightInverse hM_RInv)))
  have hMW :
      infNorm M_inv ≤ infNorm W_inv :=
    infNorm_le_of_nonneg_le M_inv W_inv hM_nonneg hW_nonneg
      (comparisonInv_le_WInv n U M_inv W_inv hUT hU_diag hM_RInv hW_RInv)
  have hWZ :
      infNorm W_inv ≤ infNorm (ZInvFormula n α β) :=
    infNorm_le_of_nonneg_le W_inv (ZInvFormula n α β)
      hW_nonneg hZ_nonneg
      (WInv_le_ZInvFormula n U W_inv hU_diag hα hβ
        hα_le_diag hβ_bound hW_RInv)
  exact ⟨hUM, hMW, hWZ⟩


/-- `1`-norm chain induced by the entrywise inverse chain. -/
theorem oneNorm_chain (n : ℕ)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    oneNorm U_inv ≤ oneNorm M_inv ∧
      oneNorm M_inv ≤ oneNorm W_inv ∧
      oneNorm W_inv ≤ oneNorm (ZInvFormula n α β) := by
  have hM_nonneg :=
    comparisonInv_nonneg n U M_inv hUT hU_diag hM_RInv
  have hW_nonneg :=
    WInv_nonneg n U W_inv hU_diag hW_RInv
  have hZ_nonneg := ZInvFormula_nonneg n hα hβ
  have hUM :
      oneNorm U_inv ≤ oneNorm M_inv :=
    oneNorm_le_of_abs_le_nonneg U_inv M_inv hM_nonneg
      (abs_inv_le_comparison_inv n U U_inv M_inv
        hUT hU_diag hInv hM_RInv
        (inv_upper_tri n (comparisonMatrix n U) M_inv
          (by
            intro i j hij
            unfold comparisonMatrix
            simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij])
          (by
            intro i
            simp [comparisonMatrix, hU_diag i])
          (linearSystemIsLeftInverse_of_isRightInverse hM_RInv)))
  have hMW :
      oneNorm M_inv ≤ oneNorm W_inv :=
    oneNorm_le_of_nonneg_le M_inv W_inv hM_nonneg hW_nonneg
      (comparisonInv_le_WInv n U M_inv W_inv hUT hU_diag hM_RInv hW_RInv)
  have hWZ :
      oneNorm W_inv ≤ oneNorm (ZInvFormula n α β) :=
    oneNorm_le_of_nonneg_le W_inv (ZInvFormula n α β)
      hW_nonneg hZ_nonneg
      (WInv_le_ZInvFormula n U W_inv hU_diag hα hβ
        hα_le_diag hβ_bound hW_RInv)
  exact ⟨hUM, hMW, hWZ⟩


/-- `2`-norm chain induced by the entrywise inverse chain. -/
theorem opNorm2_chain (n : ℕ)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    complexMatrixOp2 (realRectToCMatrix U_inv) ≤
        complexMatrixOp2 (realRectToCMatrix M_inv) ∧
      complexMatrixOp2 (realRectToCMatrix M_inv) ≤
        complexMatrixOp2 (realRectToCMatrix W_inv) ∧
      complexMatrixOp2 (realRectToCMatrix W_inv) ≤
        complexMatrixOp2 (realRectToCMatrix (ZInvFormula n α β)) := by
  have hM_nonneg :=
    comparisonInv_nonneg n U M_inv hUT hU_diag hM_RInv
  have hW_nonneg :=
    WInv_nonneg n U W_inv hU_diag hW_RInv
  have hUM :
      complexMatrixOp2 (realRectToCMatrix U_inv) ≤
        complexMatrixOp2 (realRectToCMatrix M_inv) :=
    opNorm2_le_of_abs_le U_inv M_inv
      (abs_inv_le_comparison_inv n U U_inv M_inv
        hUT hU_diag hInv hM_RInv
        (inv_upper_tri n (comparisonMatrix n U) M_inv
          (by
            intro i j hij
            unfold comparisonMatrix
            simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij])
          (by
            intro i
            simp [comparisonMatrix, hU_diag i])
          (linearSystemIsLeftInverse_of_isRightInverse hM_RInv)))
  have hMW :
      complexMatrixOp2 (realRectToCMatrix M_inv) ≤
        complexMatrixOp2 (realRectToCMatrix W_inv) :=
    opNorm2_le_of_nonneg_le M_inv W_inv hM_nonneg
      (comparisonInv_le_WInv n U M_inv W_inv
        hUT hU_diag hM_RInv hW_RInv)
  have hWZ :
      complexMatrixOp2 (realRectToCMatrix W_inv) ≤
        complexMatrixOp2 (realRectToCMatrix (ZInvFormula n α β)) :=
    opNorm2_le_of_nonneg_le W_inv (ZInvFormula n α β)
      hW_nonneg
      (WInv_le_ZInvFormula n U W_inv hU_diag hα hβ
        hα_le_diag hβ_bound hW_RInv)
  exact ⟨hUM, hMW, hWZ⟩


/-- absolute-norm vector chain induced by the entrywise
inverse chain. -/
theorem absolute_norm_vector_chain (n : ℕ)
    {ν : CVec n → ℝ} (hν : IsComplexVectorNorm ν)
    (habs : IsAbsoluteComplexVectorNorm ν)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|)
    (z : CVec n) :
    ν (complexMatrixVecMul (complexAbsMatrix (realRectToCMatrix U_inv))
          (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix M_inv) (complexAbsVec z)) ∧
      ν (complexMatrixVecMul (realRectToCMatrix M_inv) (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix W_inv) (complexAbsVec z)) ∧
      ν (complexMatrixVecMul (realRectToCMatrix W_inv) (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix (ZInvFormula n α β))
          (complexAbsVec z)) := by
  have hM_nonneg :=
    comparisonInv_nonneg n U M_inv hUT hU_diag hM_RInv
  have hW_nonneg :=
    WInv_nonneg n U W_inv hU_diag hW_RInv
  have hZ_nonneg := ZInvFormula_nonneg n hα hβ
  have hUM :
      ν (complexMatrixVecMul (complexAbsMatrix (realRectToCMatrix U_inv))
            (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix M_inv) (complexAbsVec z)) := by
    have hA :
        ∀ i j : Fin n, absMatrixRect U_inv i j ≤ M_inv i j := by
      intro i j
      simpa [absMatrixRect] using
        (abs_inv_le_comparison_inv n U U_inv M_inv
          hUT hU_diag hInv hM_RInv
          (inv_upper_tri n (comparisonMatrix n U) M_inv
            (by
              intro i j hij
              unfold comparisonMatrix
              simp [show i ≠ j from Fin.ne_of_val_ne (by omega), hUT i j hij])
            (by
              intro i
              simp [comparisonMatrix, hU_diag i])
            (linearSystemIsLeftInverse_of_isRightInverse hM_RInv))) i j
    simpa [realRectToCMatrix_absMatrixRect] using
      (absolute_norm_vec_le_of_nonneg_le hν habs
        (absMatrixRect U_inv) M_inv
        (by intro i j; exact abs_nonneg _)
        hM_nonneg hA z)
  have hMW :
      ν (complexMatrixVecMul (realRectToCMatrix M_inv) (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix W_inv) (complexAbsVec z)) :=
    absolute_norm_vec_le_of_nonneg_le hν habs
      M_inv W_inv hM_nonneg hW_nonneg
      (comparisonInv_le_WInv n U M_inv W_inv
        hUT hU_diag hM_RInv hW_RInv) z
  have hWZ :
      ν (complexMatrixVecMul (realRectToCMatrix W_inv) (complexAbsVec z)) ≤
        ν (complexMatrixVecMul (realRectToCMatrix (ZInvFormula n α β))
          (complexAbsVec z)) :=
    absolute_norm_vec_le_of_nonneg_le hν habs
      W_inv (ZInvFormula n α β) hW_nonneg hZ_nonneg
      (WInv_le_ZInvFormula n U W_inv hU_diag hα hβ
        hα_le_diag hβ_bound hW_RInv) z
  exact ⟨hUM, hMW, hWZ⟩










































































































































/-- support**: under `β ≤ 1`, the source `1`-norm of `U⁻¹`
is bounded by the same `Z(U)` endpoint. -/
theorem oneNorm_upperBound (n : ℕ) (hn : 0 < n)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    oneNorm U_inv ≤ (1 / α) * (2 : ℝ) ^ (n - 1) := by
  have honeChain :=
    oneNorm_chain n U U_inv M_inv W_inv
      hUT hU_diag hInv hM_RInv hW_RInv hα hβ hα_le_diag hβ_bound
  exact honeChain.1.trans
    (honeChain.2.1.trans
      (honeChain.2.2.trans
        (ZInvFormula_oneNorm_upperBound n hn hα hβ hβ1)))


/-- support**: under `β ≤ 1`, the source `2`-norm of `U⁻¹`
is bounded by the same `Z(U)` endpoint. -/
theorem opNorm2_upperBound (n : ℕ) (hn : 0 < n)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ) {α β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα_le_diag : ∀ i : Fin n, α ≤ |U i i|)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    complexMatrixOp2 (realRectToCMatrix U_inv) ≤
      (1 / α) * (2 : ℝ) ^ (n - 1) := by
  have hchain :=
    opNorm2_chain n U U_inv M_inv W_inv
      hUT hU_diag hInv hM_RInv hW_RInv hα hβ hα_le_diag hβ_bound
  exact hchain.1.trans
    (hchain.2.1.trans
      (hchain.2.2.trans
        (ZInvFormula_opNorm2_upperBound n hn hα hβ hβ1)))
























































































































































private theorem comparisonInverseAbsVec_nonneg (n : ℕ)
    (U M_inv : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (i : Fin n) :
    0 ≤ comparisonInverseAbsVec M_inv z i := by
  have hM_nonneg :=
    comparisonInv_nonneg n U M_inv hUT hU_diag hM_RInv
  unfold comparisonInverseAbsVec
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM_nonneg i j) (abs_nonneg _))


private theorem WInverseAbsVec_nonneg (n : ℕ)
    (U W_inv : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (i : Fin n) :
    0 ≤ WInverseAbsVec W_inv z i := by
  have hW_nonneg :=
    WInv_nonneg n U W_inv hU_diag hW_RInv
  unfold WInverseAbsVec
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hW_nonneg i j) (abs_nonneg _))


/-- the `M(U)` bound vector is componentwise bounded by the
`W(U)` bound vector. -/
theorem comparisonInverseAbsVec_le_WInverseAbsVec (n : ℕ)
    (U M_inv W_inv : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv) :
    ∀ i : Fin n,
      comparisonInverseAbsVec M_inv z i ≤
        WInverseAbsVec W_inv z i := by
  have hMW :=
    comparisonInv_le_WInv n U M_inv W_inv hUT hU_diag hM_RInv hW_RInv
  intro i
  unfold comparisonInverseAbsVec WInverseAbsVec
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hMW i j) (abs_nonneg _)


/-- the displayed `∞`-norm quantity obtained from `M(U)` is
bounded by the corresponding `W(U)` quantity.  The source flop counts are cost
claims; this theorem records the mathematical correctness of the two exact
triangular-solve quantities. -/
theorem comparisonInverseAbsVecInfNorm_le_WInverseAbsVecInfNorm (n : ℕ)
    (U M_inv W_inv : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv) :
    comparisonInverseAbsVecInfNorm M_inv z ≤
      WInverseAbsVecInfNorm W_inv z := by
  unfold comparisonInverseAbsVecInfNorm WInverseAbsVecInfNorm
  apply infNormVec_le_of_abs_le
  · intro i
    have hM_nonneg :=
      comparisonInverseAbsVec_nonneg n U M_inv z hUT hU_diag hM_RInv i
    have hW_nonneg :=
      WInverseAbsVec_nonneg n U W_inv z hU_diag hW_RInv i
    calc
      |comparisonInverseAbsVec M_inv z i|
          = comparisonInverseAbsVec M_inv z i :=
            abs_of_nonneg hM_nonneg
      _ ≤ WInverseAbsVec W_inv z i :=
            comparisonInverseAbsVec_le_WInverseAbsVec n U M_inv W_inv z
              hUT hU_diag hM_RInv hW_RInv i
      _ = |WInverseAbsVec W_inv z i| := by
            rw [abs_of_nonneg hW_nonneg]
      _ ≤ infNormVec (WInverseAbsVec W_inv z) :=
            abs_le_infNormVec (WInverseAbsVec W_inv z) i
  · exact infNormVec_nonneg (WInverseAbsVec W_inv z)






































































































/-- packaged `∞/1/2` norm chains in the source notation
using the minimum diagonal magnitude. -/
theorem full_norm_chain (n : ℕ) (hn : 0 < n)
    (U U_inv M_inv W_inv : Fin n → Fin n → ℝ)
    (i0 : Fin n) {β : ℝ}
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hInv : IsInverse n U U_inv)
    (hM_RInv : IsRightInverse n (comparisonMatrix n U) M_inv)
    (hW_RInv : IsRightInverse n (upperComparisonEnvelope n U) W_inv)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ_bound : ∀ i j : Fin n, i.val < j.val → |U i j| ≤ β * |U i i|) :
    let α : ℝ :=
      Finset.inf' Finset.univ ⟨i0, Finset.mem_univ i0⟩
        (fun k : Fin n => |U k k|)
    (1 / α ≤ infNorm U_inv ∧
        infNorm U_inv ≤ infNorm M_inv ∧
        infNorm M_inv ≤ infNorm W_inv ∧
        infNorm W_inv ≤ infNorm (ZInvFormula n α β) ∧
        infNorm (ZInvFormula n α β) ≤
          (1 / α) * (2 : ℝ) ^ (n - 1)) ∧
      (1 / α ≤ oneNorm U_inv ∧
        oneNorm U_inv ≤ oneNorm M_inv ∧
        oneNorm M_inv ≤ oneNorm W_inv ∧
        oneNorm W_inv ≤ oneNorm (ZInvFormula n α β) ∧
        oneNorm (ZInvFormula n α β) ≤
          (1 / α) * (2 : ℝ) ^ (n - 1)) ∧
      (1 / α ≤ complexMatrixOp2 (realRectToCMatrix U_inv) ∧
        complexMatrixOp2 (realRectToCMatrix U_inv) ≤
          complexMatrixOp2 (realRectToCMatrix M_inv) ∧
        complexMatrixOp2 (realRectToCMatrix M_inv) ≤
          complexMatrixOp2 (realRectToCMatrix W_inv) ∧
        complexMatrixOp2 (realRectToCMatrix W_inv) ≤
          complexMatrixOp2 (realRectToCMatrix (ZInvFormula n α β)) ∧
        complexMatrixOp2 (realRectToCMatrix (ZInvFormula n α β)) ≤
          (1 / α) * (2 : ℝ) ^ (n - 1)) := by
  classical
  let α : ℝ :=
    Finset.inf' Finset.univ ⟨i0, Finset.mem_univ i0⟩
      (fun k : Fin n => |U k k|)
  rcases Finset.exists_mem_eq_inf'
      (s := Finset.univ) ⟨i0, Finset.mem_univ i0⟩
      (fun k : Fin n => |U k k|) with
    ⟨k, _hk_mem, hα_eq⟩
  have hα : 0 < α := by
    dsimp [α]
    rw [hα_eq]
    exact abs_pos.mpr (hU_diag k)
  have hα_le_diag : ∀ i : Fin n, α ≤ |U i i| := by
    intro i
    simpa [α] using
      (Finset.inf'_le (s := Finset.univ)
        (f := fun k : Fin n => |U k k|) (b := i) (Finset.mem_univ i))
  have hDD : IsDiagDominantUpper n U := by
    refine ⟨hUT, hU_diag, ?_⟩
    intro i j hij
    have hdiag_nonneg : 0 ≤ |U i i| := abs_nonneg (U i i)
    calc
      |U i j| ≤ β * |U i i| := hβ_bound i j hij
      _ ≤ |U i i| := by nlinarith
  have hInfChain :=
    infNorm_chain n U U_inv M_inv W_inv
      hUT hU_diag hInv hM_RInv hW_RInv hα hβ hα_le_diag hβ_bound
  have hOneChain :=
    oneNorm_chain n U U_inv M_inv W_inv
      hUT hU_diag hInv hM_RInv hW_RInv hα hβ hα_le_diag hβ_bound
  have hOp2Chain :=
    opNorm2_chain n U U_inv M_inv W_inv
      hUT hU_diag hInv hM_RInv hW_RInv hα hβ hα_le_diag hβ_bound
  have hInfLower :
      1 / α ≤ infNorm U_inv :=
    infNorm_lowerBound n U U_inv i0 hDD hInv
  have hOneLower :
      1 / α ≤ oneNorm U_inv := by
    calc
      1 / α = 1 / |U k k| := by
        simpa [α] using congrArg (fun x : ℝ => 1 / x) hα_eq
      _ ≤ oneNorm U_inv :=
        oneNorm_lowerBound n U U_inv k hUT hU_diag hInv
  have hOp2Lower :
      1 / α ≤ complexMatrixOp2 (realRectToCMatrix U_inv) := by
    calc
      1 / α = 1 / |U k k| := by
        simpa [α] using congrArg (fun x : ℝ => 1 / x) hα_eq
      _ ≤ complexMatrixOp2 (realRectToCMatrix U_inv) :=
        opNorm2_lowerBound n U U_inv k hUT hU_diag hInv
  have hInfUpperZ :
      infNorm (ZInvFormula n α β) ≤
        (1 / α) * (2 : ℝ) ^ (n - 1) :=
    ZInvFormula_infNorm_upperBound n hn hα hβ hβ1
  have hOneUpperZ :
      oneNorm (ZInvFormula n α β) ≤
        (1 / α) * (2 : ℝ) ^ (n - 1) :=
    ZInvFormula_oneNorm_upperBound n hn hα hβ hβ1
  have hOp2UpperZ :
      complexMatrixOp2 (realRectToCMatrix (ZInvFormula n α β)) ≤
        (1 / α) * (2 : ℝ) ^ (n - 1) :=
    ZInvFormula_opNorm2_upperBound n hn hα hβ hβ1
  exact ⟨⟨hInfLower, hInfChain.1, hInfChain.2.1, hInfChain.2.2, hInfUpperZ⟩,
    ⟨⟨hOneLower, hOneChain.1, hOneChain.2.1, hOneChain.2.2, hOneUpperZ⟩,
      ⟨hOp2Lower, hOp2Chain.1, hOp2Chain.2.1, hOp2Chain.2.2, hOp2UpperZ⟩⟩⟩

end NumStability

import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Solvers.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Specifications.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.SeminormalForm.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.BackwardError.Symmetrization.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ComponentwiseSensitivity.ComponentwisePerturbation.UnderdeterminedSpec
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.LinearizedComponentwiseSensitivity
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.SingularValues.Basic
import ComputationalMathematics.Analysis.SingularValues.Realification

namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-!
# GeneralRank


-/

private noncomputable def GeneralRankCounterexampleA :
    Fin 3 -> Fin 3 -> Real :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
private noncomputable def GeneralRankCounterexampleAplus :
    Fin 3 -> Fin 3 -> Real :=
  GeneralRankCounterexampleA
private noncomputable def GeneralRankCounterexampleDeltaA :
    Fin 3 -> Fin 3 -> Real :=
  ![![0, 1 / 20, 0], ![0, 0, 1 / 20], ![0, 0, 0]]
private noncomputable def GeneralRankCounterexampleB :
    Fin 3 -> Fin 3 -> Real :=
  ![![1, 1 / 20, 0], ![0, 1, 1 / 20], ![0, 0, 0]]
private noncomputable def GeneralRankCounterexampleBplus :
    Fin 3 -> Fin 3 -> Real :=
  ![![160400 / 160401, -8000 / 160401, 0],
    ![20 / 160401, 160000 / 160401, 0],
    ![-400 / 160401, 8020 / 160401, 0]]
private noncomputable def GeneralRankCounterexampleb :
    Fin 3 -> Real :=
  ![0, 1, 0]
private noncomputable def GeneralRankCounterexampleDeltab :
    Fin 3 -> Real :=
  ![-1 / 20, 0, 0]
private noncomputable def GeneralRankCounterexamplex :
    Fin 3 -> Real :=
  ![0, 1, 0]
private noncomputable def GeneralRankCounterexampley :
    Fin 3 -> Real :=
  ![-16020 / 160401, 159999 / 160401, 8040 / 160401]
private theorem general_rank_counterexample_A_moorePenrose :
    RectMoorePenrosePseudoinverse 3 3
      GeneralRankCounterexampleA
      GeneralRankCounterexampleAplus := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleA,
        GeneralRankCounterexampleAplus, rectMatMul,
        Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleA,
        GeneralRankCounterexampleAplus, rectMatMul,
        Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleA,
        GeneralRankCounterexampleAplus, rectMatMul,
        Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleA,
        GeneralRankCounterexampleAplus, rectMatMul,
        Fin.sum_univ_succ]
private theorem general_rank_counterexample_B_moorePenrose :
    RectMoorePenrosePseudoinverse 3 3
      GeneralRankCounterexampleB
      GeneralRankCounterexampleBplus := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleB,
        GeneralRankCounterexampleBplus, rectMatMul,
        Fin.sum_univ_succ] <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleB,
        GeneralRankCounterexampleBplus, rectMatMul,
        Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleB,
        GeneralRankCounterexampleBplus, rectMatMul,
        Fin.sum_univ_succ] <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GeneralRankCounterexampleB,
        GeneralRankCounterexampleBplus, rectMatMul,
        Fin.sum_univ_succ]
private theorem general_rank_counterexample_matrix_perturbation :
    GeneralRankCounterexampleB =
      GeneralRankCounterexampleA +
        GeneralRankCounterexampleDeltaA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GeneralRankCounterexampleA,
      GeneralRankCounterexampleB,
      GeneralRankCounterexampleDeltaA]
private theorem general_rank_counterexample_equal_rank :
    (Matrix.of GeneralRankCounterexampleA).rank =
      (Matrix.of GeneralRankCounterexampleB).rank := by
  have hRange :
      LinearMap.range
          ((Matrix.of GeneralRankCounterexampleA :
            Matrix (Fin 3) (Fin 3) Real).mulVecLin) =
        LinearMap.range
          ((Matrix.of GeneralRankCounterexampleB :
            Matrix (Fin 3) (Fin 3) Real).mulVecLin) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨![z 0 - z 1 / 20, z 1, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [GeneralRankCounterexampleA,
          GeneralRankCounterexampleB, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ]
      ring_nf
    · rintro _ ⟨z, rfl⟩
      refine ⟨![z 0 + z 1 / 20, z 1 + z 2 / 20, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [GeneralRankCounterexampleA,
          GeneralRankCounterexampleB, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ] <;> ring
  change Module.finrank Real
      (LinearMap.range
        ((Matrix.of GeneralRankCounterexampleA :
          Matrix (Fin 3) (Fin 3) Real).mulVecLin)) =
    Module.finrank Real
      (LinearMap.range
        ((Matrix.of GeneralRankCounterexampleB :
          Matrix (Fin 3) (Fin 3) Real).mulVecLin))
  rw [hRange]
private theorem general_rank_counterexample_source_solution :
    rectMatMulVec GeneralRankCounterexampleAplus
        GeneralRankCounterexampleb =
      GeneralRankCounterexamplex := by
  funext i
  fin_cases i <;>
    norm_num [GeneralRankCounterexampleA,
      GeneralRankCounterexampleAplus,
      GeneralRankCounterexampleb,
      GeneralRankCounterexamplex, rectMatMulVec,
      Fin.sum_univ_succ]
private theorem general_rank_counterexample_perturbed_solution :
    rectMatMulVec GeneralRankCounterexampleBplus
        (GeneralRankCounterexampleb +
          GeneralRankCounterexampleDeltab) =
      GeneralRankCounterexampley := by
  funext i
  fin_cases i <;>
    norm_num [GeneralRankCounterexampleBplus,
      GeneralRankCounterexampleb,
      GeneralRankCounterexampleDeltab,
      GeneralRankCounterexampley, rectMatMulVec,
      Fin.sum_univ_succ]
private theorem general_rank_counterexample_zero_residual :
    GeneralRankCounterexampleb -
        rectMatMulVec GeneralRankCounterexampleA
          GeneralRankCounterexamplex =
      0 := by
  funext i
  fin_cases i <;>
    norm_num [GeneralRankCounterexampleA,
      GeneralRankCounterexampleb,
      GeneralRankCounterexamplex, rectMatMulVec,
      Fin.sum_univ_succ]
private theorem general_rank_counterexample_A_rectOpNorm2Le_one :
    rectOpNorm2Le GeneralRankCounterexampleA 1 := by
  intro z
  apply (sq_le_sq₀ (vecNorm2_nonneg _)
    (by simpa using vecNorm2_nonneg z)).mp
  rw [vecNorm2_sq, mul_pow, vecNorm2_sq]
  unfold vecNorm2Sq
  simp only [one_pow, one_mul]
  have haction :
      rectMatMulVec GeneralRankCounterexampleA z =
        (![z 0, z 1, 0] : Fin 3 -> Real) := by
    funext i
    fin_cases i <;>
      simp [GeneralRankCounterexampleA, rectMatMulVec,
        Fin.sum_univ_succ]
  rw [haction]
  simp [Fin.sum_univ_succ]
  exact sq_nonneg (z 2)
private theorem general_rank_counterexample_DeltaA_rectOpNorm2Le :
    rectOpNorm2Le GeneralRankCounterexampleDeltaA (1 / 20) := by
  intro z
  have hc : (0 : Real) <= 1 / 20 := by norm_num
  apply (sq_le_sq₀ (vecNorm2_nonneg _)
    (mul_nonneg hc (vecNorm2_nonneg z))).mp
  rw [vecNorm2_sq, mul_pow, vecNorm2_sq]
  unfold vecNorm2Sq
  have haction :
      rectMatMulVec GeneralRankCounterexampleDeltaA z =
        (![z 1 / 20, z 2 / 20, 0] : Fin 3 -> Real) := by
    funext i
    fin_cases i <;>
      simp [GeneralRankCounterexampleDeltaA, rectMatMulVec,
        Fin.sum_univ_succ] <;> ring
  rw [haction]
  simp [Fin.sum_univ_succ]
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
private theorem general_rank_counterexample_A_op2_eq_one :
    complexMatrixOp2
        (realRectToCMatrix GeneralRankCounterexampleA) =
      1 := by
  apply le_antisymm
  · exact complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le _
      (by norm_num) general_rank_counterexample_A_rectOpNorm2Le_one
  · have hcert :=
      rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le
        GeneralRankCounterexampleA le_rfl
        (finiteBasisVec (0 : Fin 3))
    have himage :
        rectMatMulVec GeneralRankCounterexampleA
            (finiteBasisVec (0 : Fin 3)) =
          (![1, 0, 0] : Fin 3 -> Real) := by
      funext i
      fin_cases i <;>
        simp [GeneralRankCounterexampleA, rectMatMulVec,
          finiteBasisVec]
    rw [himage, linearSystemVecNorm2_finiteBasisVec] at hcert
    have himageNorm : vecNorm2 (![1, 0, 0] : Fin 3 -> Real) = 1 := by
      unfold vecNorm2 vecNorm2Sq
      norm_num [Fin.sum_univ_succ]
    rw [himageNorm] at hcert
    simpa using hcert
private theorem general_rank_counterexample_Aplus_op2_eq_one :
    complexMatrixOp2
        (realRectToCMatrix GeneralRankCounterexampleAplus) =
      1 := by
  simpa [GeneralRankCounterexampleAplus] using
    general_rank_counterexample_A_op2_eq_one
private theorem general_rank_counterexample_DeltaA_op2_eq :
    complexMatrixOp2
        (realRectToCMatrix GeneralRankCounterexampleDeltaA) =
      1 / 20 := by
  apply le_antisymm
  · exact complexMatrixOp2_realRectToCMatrix_le_of_rectOpNorm2Le _
      (by norm_num)
      general_rank_counterexample_DeltaA_rectOpNorm2Le
  · have hcert :=
      rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le
        GeneralRankCounterexampleDeltaA le_rfl
        (finiteBasisVec (1 : Fin 3))
    have himage :
        rectMatMulVec GeneralRankCounterexampleDeltaA
            (finiteBasisVec (1 : Fin 3)) =
          (![1 / 20, 0, 0] : Fin 3 -> Real) := by
      funext i
      fin_cases i <;>
        simp [GeneralRankCounterexampleDeltaA, rectMatMulVec,
          finiteBasisVec]
    rw [himage, linearSystemVecNorm2_finiteBasisVec] at hcert
    have himageNorm :
        vecNorm2 (![1 / 20, 0, 0] : Fin 3 -> Real) = 1 / 20 := by
      unfold vecNorm2 vecNorm2Sq
      rw [show (∑ i : Fin 3,
          (![1 / 20, 0, 0] : Fin 3 -> Real) i ^ 2) =
          (1 / 20 : Real) ^ 2 by norm_num [Fin.sum_univ_succ]]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num : (0 : Real) < 1 / 20)]
    rw [himageNorm] at hcert
    simpa using hcert
private theorem general_rank_counterexample_x_norm :
    vecNorm2 GeneralRankCounterexamplex = 1 := by
  unfold vecNorm2 vecNorm2Sq
  norm_num [GeneralRankCounterexamplex, Fin.sum_univ_succ]
private theorem general_rank_counterexample_Deltab_norm :
    vecNorm2 GeneralRankCounterexampleDeltab = 1 / 20 := by
  unfold vecNorm2 vecNorm2Sq
  rw [show (∑ i : Fin 3,
      GeneralRankCounterexampleDeltab i ^ 2) =
      (1 / 20 : Real) ^ 2 by
        norm_num [GeneralRankCounterexampleDeltab,
          Fin.sum_univ_succ]]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num : (0 : Real) < 1 / 20)]
private theorem general_rank_counterexample_residual_norm :
    vecNorm2
        (GeneralRankCounterexampleb -
          rectMatMulVec GeneralRankCounterexampleA
            GeneralRankCounterexamplex) =
      0 := by
  rw [general_rank_counterexample_zero_residual]
  unfold vecNorm2 vecNorm2Sq
  simp
private theorem general_rank_counterexample_solution_difference_sq :
    vecNorm2
        (GeneralRankCounterexampley -
          GeneralRankCounterexamplex) ^ 2 =
      321443604 / 25728480801 := by
  rw [vecNorm2_sq]
  unfold vecNorm2Sq
  norm_num [GeneralRankCounterexampley,
    GeneralRankCounterexamplex, Fin.sum_univ_succ]
private theorem general_rank_counterexample_strict_violation :
    wedinSolutionRelativeRHS 1 (1 / 20) 1 1 0 <
      vecNorm2
          (GeneralRankCounterexampley -
            GeneralRankCounterexamplex) /
        vecNorm2 GeneralRankCounterexamplex := by
  rw [general_rank_counterexample_x_norm, div_one]
  have hRHS :
      wedinSolutionRelativeRHS 1 (1 / 20) 1 1 0 =
        2 / 19 := by
    unfold wedinSolutionRelativeRHS
    simp only [mul_zero, zero_div, add_zero, mul_one, one_mul]
    norm_num
  rw [hRHS]
  have hnonneg := vecNorm2_nonneg
    (GeneralRankCounterexampley -
      GeneralRankCounterexamplex)
  have hsq :=
    general_rank_counterexample_solution_difference_sq
  have hstrict :
      (2 / 19 : Real) ^ 2 < 321443604 / 25728480801 := by
    norm_num
  nlinarith
/-- Source-discrepancy certificate for the sentence on,
 claiming that holds unchanged under the sole
additional hypothesis `rank B = rank A`.

The witnesses satisfy both Moore--Penrose specifications, equal matrix rank,
the exact perturbation equations, the `eps = 1/20` matrix and data budgets,
and the printed smallness condition.  Their source residual is zero.  The
last conjunct is the strict reverse of the equation, so the literal
unchanged-bound claim cannot be a valid theorem in this generality. -/
theorem general_rank_unchanged_source_discrepancy :
    ∃ (A Aplus DeltaA B Bplus : Fin 3 -> Fin 3 -> Real)
      (b Deltab x y : Fin 3 -> Real),
      RectMoorePenrosePseudoinverse 3 3 A Aplus ∧
      RectMoorePenrosePseudoinverse 3 3 B Bplus ∧
      (Matrix.of A).rank = (Matrix.of B).rank ∧
      B = A + DeltaA ∧
      rectMatMulVec Aplus b = x ∧
      rectMatMulVec Bplus (b + Deltab) = y ∧
      b - rectMatMulVec A x = 0 ∧
      complexMatrixOp2 (realRectToCMatrix A) = 1 ∧
      complexMatrixOp2 (realRectToCMatrix Aplus) = 1 ∧
      complexMatrixOp2 (realRectToCMatrix DeltaA) = 1 / 20 ∧
      vecNorm2 x = 1 ∧
      vecNorm2 (b - rectMatMulVec A x) = 0 ∧
      vecNorm2 Deltab = 1 / 20 ∧
      complexMatrixOp2 (realRectToCMatrix DeltaA) ≤
        (1 / 20) * complexMatrixOp2 (realRectToCMatrix A) ∧
      vecNorm2 Deltab ≤
        (1 / 20) *
          (complexMatrixOp2 (realRectToCMatrix A) * vecNorm2 x +
            vecNorm2 (b - rectMatMulVec A x)) ∧
      (complexMatrixOp2 (realRectToCMatrix A) *
          complexMatrixOp2 (realRectToCMatrix Aplus)) * (1 / 20) < 1 ∧
      wedinSolutionRelativeRHS
          (complexMatrixOp2 (realRectToCMatrix A) *
            complexMatrixOp2 (realRectToCMatrix Aplus))
          (1 / 20) (complexMatrixOp2 (realRectToCMatrix A))
          (vecNorm2 x) (vecNorm2 (b - rectMatMulVec A x)) <
        vecNorm2 (y - x) / vecNorm2 x := by
  refine ⟨GeneralRankCounterexampleA,
    GeneralRankCounterexampleAplus,
    GeneralRankCounterexampleDeltaA,
    GeneralRankCounterexampleB,
    GeneralRankCounterexampleBplus,
    GeneralRankCounterexampleb,
    GeneralRankCounterexampleDeltab,
    GeneralRankCounterexamplex,
    GeneralRankCounterexampley,
    general_rank_counterexample_A_moorePenrose,
    general_rank_counterexample_B_moorePenrose,
    general_rank_counterexample_equal_rank,
    general_rank_counterexample_matrix_perturbation,
    general_rank_counterexample_source_solution,
    general_rank_counterexample_perturbed_solution,
    general_rank_counterexample_zero_residual,
    general_rank_counterexample_A_op2_eq_one,
    general_rank_counterexample_Aplus_op2_eq_one,
    general_rank_counterexample_DeltaA_op2_eq,
    general_rank_counterexample_x_norm,
    general_rank_counterexample_residual_norm,
    general_rank_counterexample_Deltab_norm, ?_, ?_, ?_, ?_⟩
  · rw [general_rank_counterexample_DeltaA_op2_eq,
      general_rank_counterexample_A_op2_eq_one]
    norm_num
  · rw [general_rank_counterexample_Deltab_norm,
      general_rank_counterexample_A_op2_eq_one,
      general_rank_counterexample_x_norm,
      general_rank_counterexample_residual_norm]
    norm_num
  · rw [general_rank_counterexample_A_op2_eq_one,
      general_rank_counterexample_Aplus_op2_eq_one]
    norm_num
  · rw [general_rank_counterexample_A_op2_eq_one,
      general_rank_counterexample_Aplus_op2_eq_one,
      general_rank_counterexample_x_norm,
      general_rank_counterexample_residual_norm]
    have h := general_rank_counterexample_strict_violation
    rw [general_rank_counterexample_x_norm, div_one] at h
    simpa only [one_mul, div_one] using h

end NumStability

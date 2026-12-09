import ComputationalMathematics.Algorithms.LinearSystems.Triangular.InverseBounds
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.AllOrdersEnvelope
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.Factors
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.ResidualForwardBounds

/-!
# RawCube

Retained R03 owner (source): every declaration stays at this exact path
under the frozen B0005 route; wave R03 adds this module docstring only.
-/


/-


Fresh strict-audit closure for the exact inverse-column-factor part of
--, together with an honesty certificate showing that the
global all-orders envelope cannot itself be rewritten as the printed local
first-order five-factor envelope.
-/


namespace NumStability

open scoped BigOperators

/-- A unit lower-triangular order-seven witness for the distinction between
the global absolute fan-in envelope and the local first-order expansion. -/
def rawCubeCounterL : Fin 7 → Fin 7 → ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0],
    ![0, -1, -1, 1, 0, 0, 0],
    ![0, 0, -1, 2, 1, 0, 0],
    ![0, -1, 0, -1, -1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1]]

/-- Exact inverse of `rawCubeCounterL`. -/
def rawCubeCounterLInv : Fin 7 → Fin 7 → ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0],
    ![1, -1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0],
    ![1, -1, -1, -2, 1, 0, 0],
    ![0, 0, 0, -1, 1, 1, 0],
    ![0, 0, 0, 1, -1, -1, 1]]

/-- Exact inverse of the comparison matrix of the witness. -/
def rawCubeCounterComparisonInv : Fin 7 → Fin 7 → ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0],
    ![2, 2, 1, 1, 0, 0, 0],
    ![5, 5, 3, 2, 1, 0, 0],
    ![8, 8, 4, 3, 1, 1, 0],
    ![8, 8, 4, 3, 1, 1, 1]]

/-- Explicit comparison matrix of the witness. -/
def rawCubeCounterComparison : Fin 7 → Fin 7 → ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0],
    ![0, -1, -1, 1, 0, 0, 0],
    ![0, 0, -1, -2, 1, 0, 0],
    ![0, -1, 0, -1, -1, 1, 0],
    ![0, 0, 0, 0, 0, -1, 1]]

theorem rawCubeCounterL_inverse :
    IsInverse 7 rawCubeCounterL rawCubeCounterLInv := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [rawCubeCounterL, rawCubeCounterLInv,
      Fin.sum_univ_succ] <;> norm_num

theorem rawCubeCounter_comparison_eq :
    comparisonMatrix 7 rawCubeCounterL =
      rawCubeCounterComparison := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comparisonMatrix, rawCubeCounterL,
      rawCubeCounterComparison, Fin.ext_iff]

theorem rawCubeCounterComparison_rightInverse :
    IsRightInverse 7 (comparisonMatrix 7 rawCubeCounterL)
      rawCubeCounterComparisonInv := by
  rw [rawCubeCounter_comparison_eq]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rawCubeCounterComparison,
      rawCubeCounterComparisonInv, Fin.sum_univ_succ] <;>
    norm_num

theorem rawCubeCounterL_lower :
    ∀ i j : Fin 7, i.val < j.val → rawCubeCounterL i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [rawCubeCounterL] at *

theorem rawCubeCounterL_diag :
    ∀ k : Fin 7, rawCubeCounterL k k ≠ 0 := by
  intro k
  fin_cases k <;> norm_num [rawCubeCounterL]

/-- The actual seven inverse-column-factor absolute product for the witness. -/
noncomputable def rawCubeCounterAbsFan : Fin 7 → Fin 7 → ℝ :=
  fanIn7AbsMatrix 7
    (lowerColumnInverseFactor 7 rawCubeCounterL 0)
    (lowerColumnInverseFactor 7 rawCubeCounterL 1)
    (lowerColumnInverseFactor 7 rawCubeCounterL 2)
    (lowerColumnInverseFactor 7 rawCubeCounterL 3)
    (lowerColumnInverseFactor 7 rawCubeCounterL 4)
    (lowerColumnInverseFactor 7 rawCubeCounterL 5)
    (lowerColumnInverseFactor 7 rawCubeCounterL 6)

theorem rawCubeCounterAbsFan_eq :
    rawCubeCounterAbsFan =
      rawCubeCounterComparisonInv := by
  exact fanIn7AbsMatrix_eq_comparisonInverse
    rawCubeCounterL rawCubeCounterComparisonInv
    rawCubeCounterL_lower rawCubeCounterL_diag
    rawCubeCounterComparison_rightInverse

/-- Matrix underlying the global raw first-order envelope after substituting
`|b|=|L||x|`. -/
noncomputable def rawCubeCounterRaw : Fin 7 → Fin 7 → ℝ :=
  matMul 7 (absMatrix 7 rawCubeCounterL)
    (matMul 7 rawCubeCounterAbsFan
      (absMatrix 7 rawCubeCounterL))

theorem rawCubeCounterRaw_entry :
    rawCubeCounterRaw 6 0 = 32 := by
  unfold rawCubeCounterRaw
  rw [rawCubeCounterAbsFan_eq]
  (simp [matMul, absMatrix,
    rawCubeCounterL, rawCubeCounterComparisonInv,
    Fin.sum_univ_succ]; norm_num)

theorem rawCubeCounterSourceCube_entry :
    residualCubeBase 7 rawCubeCounterL
        rawCubeCounterLInv 6 0 = 24 := by
  (simp [residualCubeBase, matMul, absMatrix,
    rawCubeCounterL, rawCubeCounterLInv,
    Fin.sum_univ_succ]; norm_num)

/-- **Honesty certificate for the fresh audit.** Even when all seven
`M_k` are the literal exact inverses of the source column factors, the global
all-orders absolute envelope cannot be reduced pointwise to the printed
five-factor first-order cube: at entry `(7,1)` the two matrices are `32` and
`24`. the source does not assert this false reduction; it expands the
local perturbations first and sends their cross terms to `O(u²)`. -/
theorem raw_inverse_factor_envelope_not_le_source_cube :
    ¬ rawCubeCounterRaw 6 0 ≤
      residualCubeBase 7 rawCubeCounterL
        rawCubeCounterLInv 6 0 := by
  rw [rawCubeCounterRaw_entry,
    rawCubeCounterSourceCube_entry]
  norm_num

end NumStability

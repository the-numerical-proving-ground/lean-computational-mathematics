import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Solve.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidt
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.ModifiedGramSchmidt.CorrectedRecurrence.Core
import ComputationalMathematics.Algorithms.RankOneUpdate
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.HouseholderQMethod.UnderdeterminedSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.RowwiseBackwardError

/-!
# Rounded Replay

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

--
-- corrected MGS formation on.





namespace NumStability

open scoped BigOperators

noncomputable section

/-! ## A rounded corrected-MGS step -/













































































































































































































































/-! ## The backward loop and its repaired-action majorant -/




























































































































































































































/-! ## A rowwise action certificate for a fixed triangular-solve vector -/



































































































/-! ## Explicit rank-one system corrections -/






































































































/-! ## The repair and the triangular-solve perturbation-/

/-- The pure correction map gives the exact action split
`Qrepair*y = P21*y + F*(P11*y)`. -/
theorem mgs_repaired_action_eq {m n : Nat}
    (P11 : Fin n -> Fin n -> Real)
    (P21 Qrepair F : Fin m -> Fin n -> Real)
    (hrepair : MGSCorrectionMapData m n P11 P21 Qrepair F)
    (y : Fin n -> Real) :
    MGSNaiveFormation Qrepair y =
      fun i => MGSNaiveFormation P21 y i +
        rectMatMulVec F (rectMatMulVec P11 y) i := by
  rw [hrepair.add_factor_eq]
  unfold MGSNaiveFormation
  calc
    rectMatMulVec
        (fun i j => P21 i j + matMulRect m n n F P11 i j) y =
        fun i => rectMatMulVec P21 y i +
          rectMatMulVec (matMulRect m n n F P11) y i :=
      rectMatMulVec_mat_add P21 (matMulRect m n n F P11) y
    _ = fun i => rectMatMulVec P21 y i +
        rectMatMulVec F (rectMatMulVec P11 y) i := by
      rw [matMulRect_eq_rectMatMul, rectMatMulVec_rectMatMul]

/-- Fold the computed triangular-solve perturbation into the repaired economy
factor perturbation. -/
noncomputable def MGSFoldedDeltaAT {m n : Nat}
    (Qrepair : Fin n -> Fin m -> Real)
    (DeltaAT : Fin n -> Fin m -> Real)
    (DeltaR : Fin m -> Fin m -> Real) : Fin n -> Fin m -> Real :=
  fun i j => DeltaAT i j + matMulRect n m m Qrepair DeltaR i j

/-- Exact economy-factor identity after folding `DeltaR` into `Rhat`. -/
theorem mgs_folded_deltaAT_factor {m n : Nat}
    (AT DeltaAT : Fin n -> Fin m -> Real)
    (Qrepair : Fin n -> Fin m -> Real)
    (Rhat DeltaR : Fin m -> Fin m -> Real)
    (hfactor : forall i j,
      AT i j + DeltaAT i j = matMulRect n m m Qrepair Rhat i j) :
    forall i j,
      AT i j + MGSFoldedDeltaAT Qrepair DeltaAT DeltaR i j =
        matMulRect n m m Qrepair
          (fun a b => Rhat a b + DeltaR a b) i j := by
  intro i j
  have hadd := congrFun (congrFun
    (matMulRect_add_right n m m Qrepair Rhat DeltaR) i) j
  unfold MGSFoldedDeltaAT
  calc
    AT i j +
        (DeltaAT i j + matMulRect n m m Qrepair DeltaR i j) =
        (AT i j + DeltaAT i j) +
          matMulRect n m m Qrepair DeltaR i j := by ring
    _ = matMulRect n m m Qrepair Rhat i j +
          matMulRect n m m Qrepair DeltaR i j := by rw [hfactor i j]
    _ = matMulRect n m m Qrepair
          (fun a b => Rhat a b + DeltaR a b) i j := hadd.symm

/-- Economy matrices with orthonormal columns preserve Euclidean norm. -/
theorem mgs_orthonormal_columns_action_norm_eq {m n : Nat}
    (Q : Fin n -> Fin m -> Real) (hQ : GramSchmidtOrthonormalColumns Q)
    (x : Fin m -> Real) :
    vecNorm2 (rectMatMulVec Q x) = vecNorm2 x := by
  have hforward := hQ.rectOpNorm2Le_one x
  have hQT : rectOpNorm2Le (finiteTranspose Q) 1 :=
    rectOpNorm2Le_finiteTranspose_of_rectOpNorm2Le Q (by norm_num)
      hQ.rectOpNorm2Le_one
  have hback := hQT (rectMatMulVec Q x)
  have hid := mgs_naive_transpose_action_of_orthonormal Q x hQ
  unfold MGSNaiveFormation at hid
  rw [hid] at hback
  apply le_antisymm
  . simpa using hforward
  . simpa using hback

/-- Column form of the economy isometry. -/
theorem mgs_orthonormal_columns_matMulRect_columnFrob {m n : Nat}
    (Q : Fin n -> Fin m -> Real) (R : Fin m -> Fin m -> Real)
    (hQ : GramSchmidtOrthonormalColumns Q) (j : Fin m) :
    columnFrob (matMulRect n m m Q R) j = columnFrob R j := by
  rw [columnFrob_eq_vecNorm2, columnFrob_eq_vecNorm2]
  change
    vecNorm2 (rectMatMulVec Q (fun i : Fin m => R i j)) =
      vecNorm2 (fun i : Fin m => R i j)
  exact mgs_orthonormal_columns_action_norm_eq
    Q hQ (fun i : Fin m => R i j)

set_option maxHeartbeats 800000 in
/-- Economy analogue of the lifted-`DeltaR` estimate. -/
theorem mgs_folded_deltaAT_column_bound {m n : Nat}
    (AT DeltaAT : Fin n -> Fin m -> Real)
    (Qrepair : Fin n -> Fin m -> Real)
    (Rhat DeltaR : Fin m -> Fin m -> Real)
    {etaQR etaR : Real}
    (hQ : GramSchmidtOrthonormalColumns Qrepair)
    (hfactor : forall i j,
      AT i j + DeltaAT i j = matMulRect n m m Qrepair Rhat i j)
    (_hetaQR : 0 <= etaQR)
    (hDeltaAT : forall j,
      columnFrob DeltaAT j <= etaQR * columnFrob AT j)
    (hetaR : 0 <= etaR)
    (hDeltaR : forall i j, |DeltaR i j| <= etaR * |Rhat i j|) :
    forall j,
      columnFrob (MGSFoldedDeltaAT Qrepair DeltaAT DeltaR) j <=
        (etaQR + etaR * (1 + etaQR)) * columnFrob AT j := by
  intro j
  have hmat :
      matMulRect n m m Qrepair Rhat =
        fun i j => AT i j + DeltaAT i j := by
    ext i r
    exact (hfactor i r).symm
  have hRhat :
      columnFrob Rhat j <= (1 + etaQR) * columnFrob AT j := by
    calc
      columnFrob Rhat j =
          columnFrob (matMulRect n m m Qrepair Rhat) j :=
        (mgs_orthonormal_columns_matMulRect_columnFrob
          Qrepair Rhat hQ j).symm
      _ = columnFrob (fun i r => AT i r + DeltaAT i r) j := by rw [hmat]
      _ <= columnFrob AT j + columnFrob DeltaAT j :=
        columnFrob_add_le AT DeltaAT j
      _ <= columnFrob AT j + etaQR * columnFrob AT j :=
        add_le_add_right (hDeltaAT j) _
      _ = (1 + etaQR) * columnFrob AT j := by ring
  have hDeltaRCol :
      columnFrob DeltaR j <= etaR * columnFrob Rhat j :=
    underdeterminedColumnFrob_le_of_entrywise_relative_bound
      Rhat DeltaR hetaR hDeltaR j
  have hQDeltaR :
      columnFrob (matMulRect n m m Qrepair DeltaR) j <=
        columnFrob DeltaR j := by
    have h := columnFrob_matMulRect_le_rectOpNorm2_mul_columnFrob
      Qrepair DeltaR hQ.rectOpNorm2Le_one j
    simpa using h
  calc
    columnFrob (MGSFoldedDeltaAT Qrepair DeltaAT DeltaR) j <=
        columnFrob DeltaAT j +
          columnFrob (matMulRect n m m Qrepair DeltaR) j :=
      columnFrob_add_le DeltaAT (matMulRect n m m Qrepair DeltaR) j
    _ <= etaQR * columnFrob AT j + columnFrob DeltaR j :=
      add_le_add (hDeltaAT j) hQDeltaR
    _ <= etaQR * columnFrob AT j + etaR * columnFrob Rhat j :=
      add_le_add_right hDeltaRCol _
    _ <= etaQR * columnFrob AT j +
        etaR * ((1 + etaQR) * columnFrob AT j) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hRhat hetaR) _
    _ = (etaQR + etaR * (1 + etaQR)) * columnFrob AT j := by ring

/-- A selected witness MGS `r_factor` channel. -/
structure MGSSelectedRepair {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Rhat : Fin m -> Fin m -> Real)
    (Qrepair DeltaAT : Fin n -> Fin m -> Real) (etaQR : Real) : Prop where
  upper : IsUpperTrapezoidal m m Rhat
  orthonormal : GramSchmidtOrthonormalColumns Qrepair
  factor : forall i j,
    finiteTranspose A i j + DeltaAT i j =
      matMulRect n m m Qrepair Rhat i j
  column_bound : forall j,
    columnFrob DeltaAT j <= etaQR * columnFrob (finiteTranspose A) j
  eta_nonneg : 0 <= etaQR

/-- 's MGS theorem supplies a selected repair witness. -/
theorem mgs_selected_repair_exists_of_mgs
    {m n : Nat} {A : Fin m -> Fin n -> Real}
    {Qhat : Fin n -> Fin m -> Real} {Rhat : Fin m -> Fin m -> Real}
    {c1 c2 c3 u normA kappaA higherOrder : Real}
    (hMGS : ModifiedGramSchmidtBackwardError n m
      (finiteTranspose A) Qhat Rhat
      c1 c2 c3 u normA kappaA higherOrder)
    (heta : 0 <= c3 * u) :
    exists Qrepair : Fin n -> Fin m -> Real,
      exists DeltaAT : Fin n -> Fin m -> Real,
        MGSSelectedRepair A Rhat Qrepair DeltaAT (c3 * u) := by
  rcases hMGS.r_factor with
    ⟨Qrepair, DeltaAT, hQ, hfactor, hcolumn⟩
  exact ⟨Qrepair, DeltaAT,
    { upper := hMGS.upper
      orthonormal := hQ
      factor := hfactor
      column_bound := hcolumn
      eta_nonneg := heta }⟩

/-! ## Actual-output handoff-/















































































































































































































































































































end

end NumStability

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
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Conditioning.Componentwise.UnderdeterminedSolve
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Componentwise.UnderdeterminedSolve
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Source.LeastSquares.Underdetermined.ConditionTransfer.UnderdeterminedSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Scaling

/-!
# Equation Closure

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

--
-- The Euclidean componentwise perturbation bound in.




namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-- The source specialization `E = |A| Hadamard H`. -/
noncomputable def hadamardEnvelope {m n : Nat}
    (A H : Fin m -> Fin n -> Real) : Fin m -> Fin n -> Real :=
  fun i j => |A i j| * H i j

/-- The Euclidean operator norm of the nonnegative Hadamard factor `H`. -/
noncomputable def hNorm2 {m n : Nat}
    (H : Fin m -> Fin n -> Real) : Real :=
  complexMatrixOp2 (realRectToCMatrix H)

/-- The natural-number dimension factor. -/
def dimensionFactorNat (m n : Nat) : Nat :=
  Nat.min 3 (n - m + 2)

/-- The real scalar corresponding to the dimension factor in the relation. -/
def dimensionFactor (m n : Nat) : Real :=
  (dimensionFactorNat m n : Real)

@[simp] theorem dimensionFactor_square (m : Nat) :
    dimensionFactor m m = 2 := by
  simp [dimensionFactor,
    dimensionFactorNat]

theorem dimensionFactor_of_lt {m n : Nat} (hmn : m < n) :
    dimensionFactor m n = 3 := by
  have hthree : 3 <= n - m + 2 := by omega
  simp [dimensionFactor,
    dimensionFactorNat, Nat.min_eq_left hthree]

theorem hNorm2_nonneg {m n : Nat}
    (H : Fin m -> Fin n -> Real) :
    0 <= hNorm2 H :=
  complexMatrixOp2_nonneg _

/-- Every nonnegative entry of `H` is bounded by its Euclidean operator norm. -/
theorem h_entry_le_norm2 {m n : Nat}
    (H : Fin m -> Fin n -> Real)
    (hH : forall i j, 0 <= H i j) (i : Fin m) (j : Fin n) :
    H i j <= hNorm2 H := by
  have hcoord :=
    complexMatrixEntrywiseMaxNorm_coord_le (realRectToCMatrix H) i j
  have hmax :=
    complexMatrixEntrywiseMaxNorm_le_op2 (realRectToCMatrix H)
  have habs : |H i j| <= complexMatrixOp2 (realRectToCMatrix H) := by
    calc
      |H i j| = norm (realRectToCMatrix H i j) := by
        simp [realRectToCMatrix, Complex.norm_real, Real.norm_eq_abs]
      _ <= complexMatrixEntrywiseMaxNorm (realRectToCMatrix H) := hcoord
      _ <= complexMatrixOp2 (realRectToCMatrix H) := hmax
  simpa [hNorm2, abs_of_nonneg (hH i j)] using habs

/-- The null-space term in the source first-order formula, with a
    supplied Moore--Penrose table. -/
noncomputable def nullspaceTermWith {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real) (b : Fin m -> Real) :
    Fin n -> Real :=
  let x := rectMatMulVec Aplus b
  let z := rectTransposeMulVec Aplus x
  let w := rectTransposeMulVec DeltaA z
  fun j => w j - rectMatMulVec Aplus (rectMatMulVec A w) j

/-- The pseudoinverse-range data term in the source first-order formula
, with a supplied Moore--Penrose table. -/
noncomputable def dataTermWith {m n : Nat}
    (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) : Fin n -> Real :=
  let x := rectMatMulVec Aplus b
  rectMatMulVec Aplus
    (fun i => Deltab i - rectMatMulVec DeltaA x i)

/-- The source first-order vector in the relation, retaining its two printed terms. -/
noncomputable def firstOrderWith {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real) (b Deltab : Fin m -> Real) :
    Fin n -> Real :=
  fun j =>
    nullspaceTermWith A Aplus DeltaA b j +
      dataTermWith Aplus DeltaA b Deltab j

/-- The Euclidean two-term first-order coefficient used to obtain the relation. -/
noncomputable def firstOrderTwoTermCoefficientWith {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real) (b Deltab : Fin m -> Real) : Real :=
  vecNorm2 (nullspaceTermWith A Aplus DeltaA b) +
    vecNorm2 (dataTermWith Aplus DeltaA b Deltab)

/-- The source first-order vector is bounded by its two-term coefficient. -/
theorem firstOrder_norm_le_twoTerm_coefficient_with
    {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real) (b Deltab : Fin m -> Real) :
    vecNorm2 (firstOrderWith A Aplus DeltaA b Deltab) <=
      firstOrderTwoTermCoefficientWith
        A Aplus DeltaA b Deltab := by
  simpa [firstOrderWith,
    firstOrderTwoTermCoefficientWith] using!
      (vecNorm2_add_le
        (nullspaceTermWith A Aplus DeltaA b)
        (dataTermWith Aplus DeltaA b Deltab))

/-- The supplied right inverse sends the pseudoinverse solution back to `b`. -/
theorem base_system_with {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (b : Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m) :
    rectMatMulVec A (rectMatMulVec Aplus b) = b := by
  calc
    rectMatMulVec A (rectMatMulVec Aplus b) =
        rectMatMulVec (rectMatMul A Aplus) b :=
      (rectMatMulVec_rectMatMul A Aplus b).symm
    _ = rectMatMulVec (idMatrix m) b := by rw [hRight]
    _ = b := rectMatMulVec_idMatrix b

/-- The product `Aplus*DeltaA` has the exact operator bound under
    `|DeltaA| <= |A| Hadamard H`. -/
theorem pseudoinverse_product_rectOpNorm2Le
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real)
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j) :
    rectOpNorm2Le (rectMatMul Aplus DeltaA)
      (hNorm2 H * underdeterminedCond2With A Aplus) := by
  let C : Fin n -> Fin n -> Real :=
    rectMatMul (absMatrixRect Aplus) (absMatrixRect A)
  let h : Real := hNorm2 H
  have hh : 0 <= h := by
    simpa [h] using hNorm2_nonneg H
  have hC : rectOpNorm2Le C (underdeterminedCond2With A Aplus) := by
    simpa [C, underdeterminedCond2With] using
      (rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le C le_rfl)
  have hentry : forall k j,
      |rectMatMul Aplus DeltaA k j| <= h * C k j := by
    intro k j
    calc
      |rectMatMul Aplus DeltaA k j| =
          |Finset.univ.sum (fun i : Fin m => Aplus k i * DeltaA i j)| := by
            rfl
      _ <= Finset.univ.sum
          (fun i : Fin m => |Aplus k i * DeltaA i j|) :=
        Finset.abs_sum_le_sum_abs _ _
      _ = Finset.univ.sum
          (fun i : Fin m => |Aplus k i| * |DeltaA i j|) := by
        apply Finset.sum_congr rfl
        intro i _
        exact abs_mul (Aplus k i) (DeltaA i j)
      _ <= Finset.univ.sum
          (fun i : Fin m =>
            |Aplus k i| * (|A i j| * H i j)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hDeltaA i j) (abs_nonneg _)
      _ <= Finset.univ.sum
          (fun i : Fin m => |Aplus k i| * (|A i j| * h)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (h_entry_le_norm2 H hH i j)
            (abs_nonneg _))
          (abs_nonneg _)
      _ = h * C k j := by
        simp only [C, rectMatMul, absMatrixRect]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  exact rectOpNorm2Le_of_abs_entry_le hentry
    (rectOpNorm2Le_const_mul_of_nonneg C hh hC)

/-- Transposing the source product turns
    `DeltaA^T (Aplus^T x)` into `(Aplus*DeltaA)^T x`. -/
theorem transpose_product_action {m n : Nat}
    (Aplus : Fin n -> Fin m -> Real)
    (DeltaA : Fin m -> Fin n -> Real) (x : Fin n -> Real) :
    rectTransposeMulVec DeltaA (rectTransposeMulVec Aplus x) =
      rectMatMulVec (finiteTranspose (rectMatMul Aplus DeltaA)) x := by
  ext j
  unfold rectTransposeMulVec rectMatMulVec rectMatMul finiteTranspose
  calc
    Finset.univ.sum (fun i : Fin m =>
        DeltaA i j * Finset.univ.sum (fun l : Fin n => Aplus l i * x l)) =
        Finset.univ.sum (fun i : Fin m =>
          Finset.univ.sum (fun l : Fin n =>
            DeltaA i j * (Aplus l i * x l))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = Finset.univ.sum (fun l : Fin n =>
        Finset.univ.sum (fun i : Fin m =>
          DeltaA i j * (Aplus l i * x l))) := by
      rw [Finset.sum_comm]
    _ = Finset.univ.sum (fun l : Fin n =>
        (Finset.univ.sum (fun i : Fin m => Aplus l i * DeltaA i j)) * x l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The symmetric idempotent domain projection has a contractive residual.
    This is the `z = 0` instance of the finite projection best-approximation
    lemma; no lower bound for the projector-complement norm is needed. -/
theorem projection_residual_norm_le {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A))
    (w : Fin n -> Real) :
    vecNorm2
        (fun j => w j - rectMatMulVec Aplus (rectMatMulVec A w) j) <=
      vecNorm2 w := by
  let P : Fin n -> Fin n -> Real := rectMatMul Aplus A
  have hIdemEq : rectMatMul P P = P := by
    simpa [P] using
      rectMatMul_domainProjection_idempotent_of_right_inverse A Aplus hRight
  have hIdem : forall i j, finiteMatMul P P i j = P i j := by
    intro i j
    simpa [finiteMatMul, rectMatMul] using
      congrFun (congrFun hIdemEq i) j
  have hbest :=
    finiteVecNorm2_projection_residual_le_residual_to_range_of_symmetric_idempotent
      P (by simpa [P] using hSym) hIdem w (0 : Fin n -> Real)
  have hbest' :
      vecNorm2 (fun j => w j - rectMatMulVec P w j) <= vecNorm2 w := by
    simpa [finiteVecNorm2_fin, finiteMatVec, rectMatMulVec] using hbest
  have haction :
      rectMatMulVec P w = rectMatMulVec Aplus (rectMatMulVec A w) := by
    simpa [P] using rectMatMulVec_rectMatMul Aplus A w
  rw [haction] at hbest'
  exact hbest'

/-- In the square case, `A*Aplus = I` implies `Aplus*A = I`. -/
theorem square_left_inverse {n : Nat}
    (A Aplus : Fin n -> Fin n -> Real)
    (hRight : rectMatMul A Aplus = idMatrix n) :
    rectMatMul Aplus A = idMatrix n := by
  have hRightPred : IsRightInverse n A Aplus := by
    intro i j
    have hij := congrFun (congrFun hRight i) j
    simpa [rectMatMul, idMatrix] using hij
  have hLeftPred : IsLeftInverse n A Aplus :=
    isLeftInverse_of_isRightInverse A Aplus hRightPred
  ext i j
  simpa [rectMatMul, idMatrix] using hLeftPred i j

/-- Consequently, the null-space term in the relation vanishes in the square case. -/
theorem nullspaceTerm_eq_zero_of_square {n : Nat}
    (A Aplus DeltaA : Fin n -> Fin n -> Real) (b : Fin n -> Real)
    (hRight : rectMatMul A Aplus = idMatrix n) :
    nullspaceTermWith A Aplus DeltaA b = 0 := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let z : Fin n -> Real := rectTransposeMulVec Aplus x
  let w : Fin n -> Real := rectTransposeMulVec DeltaA z
  have hLeft : rectMatMul Aplus A = idMatrix n :=
    square_left_inverse A Aplus hRight
  have hApply : rectMatMulVec Aplus (rectMatMulVec A w) = w := by
    calc
      rectMatMulVec Aplus (rectMatMulVec A w) =
          rectMatMulVec (rectMatMul Aplus A) w :=
        (rectMatMulVec_rectMatMul Aplus A w).symm
      _ = rectMatMulVec (idMatrix n) w := by rw [hLeft]
      _ = w := rectMatMulVec_idMatrix w
  ext j
  change w j - rectMatMulVec Aplus (rectMatMulVec A w) j = 0
  rw [hApply]
  exact sub_self (w j)

/-- The right-hand-side contribution is bounded by
    `cond2With(A,Aplus) * ||x||_2` when `|Deltab| <= |b|`. -/
theorem rhs_image_norm_le_cond2With {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (b Deltab : Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2 (rectMatMulVec Aplus Deltab) <=
      underdeterminedCond2With A Aplus * vecNorm2 (rectMatMulVec Aplus b) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let C : Fin n -> Fin n -> Real :=
    rectMatMul (absMatrixRect Aplus) (absMatrixRect A)
  have hAx : rectMatMulVec A x = b := by
    simpa [x] using base_system_with A Aplus b hRight
  have hC : rectOpNorm2Le C (underdeterminedCond2With A Aplus) := by
    simpa [C, underdeterminedCond2With] using
      (rectOpNorm2Le_of_complexMatrixOp2_realRectToCMatrix_le C le_rfl)
  have hpoint : forall j,
      |rectMatMulVec Aplus Deltab j| <=
        rectMatMulVec C (fun k => |x k|) j := by
    intro j
    calc
      |rectMatMulVec Aplus Deltab j| <=
          rectMatMulVec (absMatrixRect Aplus) (fun i => |Deltab i|) j := by
        simpa [rectMatMulVec, absMatrixRect] using
          abs_rectMatMulVec_le Aplus Deltab j
      _ <= rectMatMulVec (absMatrixRect Aplus) (fun i => |b i|) j := by
        unfold rectMatMulVec
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hDeltab i) (abs_nonneg _)
      _ = rectMatMulVec (absMatrixRect Aplus)
          (fun i => |rectMatMulVec A x i|) j := by
        rw [hAx]
      _ <= rectMatMulVec (absMatrixRect Aplus)
          (rectMatMulVec (absMatrixRect A) (fun k => |x k|)) j := by
        unfold rectMatMulVec
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (by
            simpa [rectMatMulVec, absMatrixRect] using
              abs_rectMatMulVec_le A x i)
          (abs_nonneg _)
      _ = rectMatMulVec C (fun k => |x k|) j := by
        simpa [C] using
          congrFun
            (rectMatMulVec_rectMatMul
              (absMatrixRect Aplus) (absMatrixRect A)
              (fun k => |x k|)).symm j
  calc
    vecNorm2 (rectMatMulVec Aplus Deltab) <=
        vecNorm2 (rectMatMulVec C (fun k => |x k|)) :=
      vecNorm2_le_of_abs_le _ _ hpoint
    _ <= underdeterminedCond2With A Aplus * vecNorm2 (fun k => |x k|) :=
      hC (fun k => |x k|)
    _ = underdeterminedCond2With A Aplus * vecNorm2 x := by
      rw [vecNorm2_abs]
    _ = underdeterminedCond2With A Aplus *
        vecNorm2 (rectMatMulVec Aplus b) := by rfl

/-- The null-space contribution has the one-projector-factor bound used in
    the strict underdetermined branch of the relation. -/
theorem nullspaceTerm_norm_le {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (b : Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hSym : IsSymmetricFiniteMatrix (rectMatMul Aplus A))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j) :
    vecNorm2 (nullspaceTermWith A Aplus DeltaA b) <=
      hNorm2 H * underdeterminedCond2With A Aplus *
        vecNorm2 (rectMatMulVec Aplus b) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let z : Fin m -> Real := rectTransposeMulVec Aplus x
  let w : Fin n -> Real := rectTransposeMulVec DeltaA z
  let B : Fin n -> Fin n -> Real := rectMatMul Aplus DeltaA
  let radius : Real := hNorm2 H * underdeterminedCond2With A Aplus
  have hradius : 0 <= radius := by
    exact mul_nonneg (hNorm2_nonneg H)
      (Cond2With_nonneg A Aplus)
  have hB : rectOpNorm2Le B radius := by
    simpa [B, radius] using
      pseudoinverse_product_rectOpNorm2Le
        A DeltaA H Aplus hH hDeltaA
  have hBt : rectOpNorm2Le (finiteTranspose B) radius :=
    rectOpNorm2Le_finiteTranspose_of_rectOpNorm2Le B hradius hB
  have hwEq : w = rectMatMulVec (finiteTranspose B) x := by
    simpa [w, z, B] using
      transpose_product_action Aplus DeltaA x
  have hw : vecNorm2 w <= radius * vecNorm2 x := by
    rw [hwEq]
    exact hBt x
  have hres :
      vecNorm2 (fun j => w j -
          rectMatMulVec Aplus (rectMatMulVec A w) j) <= vecNorm2 w :=
    projection_residual_norm_le
      A Aplus hRight hSym w
  simpa [nullspaceTermWith, x, z, w, radius,
    mul_assoc] using hres.trans hw

/-- The data contribution consists of one `f = |b|` term and one
    `E = |A| Hadamard H` term. -/
theorem dataTerm_norm_le {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (b Deltab : Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2 (dataTermWith Aplus DeltaA b Deltab) <=
      underdeterminedCond2With A Aplus * vecNorm2 (rectMatMulVec Aplus b) +
        hNorm2 H * underdeterminedCond2With A Aplus *
          vecNorm2 (rectMatMulVec Aplus b) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let B : Fin n -> Fin n -> Real := rectMatMul Aplus DeltaA
  let u : Fin n -> Real := rectMatMulVec Aplus Deltab
  let v : Fin n -> Real := rectMatMulVec B x
  let radius : Real := hNorm2 H * underdeterminedCond2With A Aplus
  have hB : rectOpNorm2Le B radius := by
    simpa [B, radius] using
      pseudoinverse_product_rectOpNorm2Le
        A DeltaA H Aplus hH hDeltaA
  have hu : vecNorm2 u <= underdeterminedCond2With A Aplus * vecNorm2 x := by
    simpa [u, x] using
      rhs_image_norm_le_cond2With
        A Aplus b Deltab hRight hDeltab
  have hv : vecNorm2 v <= radius * vecNorm2 x := by
    exact hB x
  have hterm :
      dataTermWith Aplus DeltaA b Deltab =
        fun j => u j - v j := by
    calc
      dataTermWith Aplus DeltaA b Deltab =
          rectMatMulVec Aplus
            (fun i => Deltab i - rectMatMulVec DeltaA x i) := by
        rfl
      _ = fun j => rectMatMulVec Aplus Deltab j -
          rectMatMulVec Aplus (rectMatMulVec DeltaA x) j :=
        rectMatMulVec_sub Aplus Deltab (rectMatMulVec DeltaA x)
      _ = fun j => u j - v j := by
        ext j
        simp only [u, v, B]
        rw [rectMatMulVec_rectMatMul]
  have htri : vecNorm2 (fun j => u j - v j) <= vecNorm2 u + vecNorm2 v := by
    calc
      vecNorm2 (fun j => u j - v j) =
          vecNorm2 (fun j => u j + (-v j)) := by rfl
      _ <= vecNorm2 u + vecNorm2 (fun j => -v j) :=
        vecNorm2_add_le u (fun j => -v j)
      _ = vecNorm2 u + vecNorm2 v := by rw [vecNorm2_neg]
  rw [hterm]
  calc
    vecNorm2 (fun j => u j - v j) <= vecNorm2 u + vecNorm2 v := htri
    _ <= underdeterminedCond2With A Aplus * vecNorm2 x +
        radius * vecNorm2 x := add_le_add hu hv
    _ = underdeterminedCond2With A Aplus *
          vecNorm2 (rectMatMulVec Aplus b) +
        hNorm2 H * underdeterminedCond2With A Aplus *
          vecNorm2 (rectMatMulVec Aplus b) := by
      rfl

/-- supplied-pseudoinverse coefficient
    bound.  The proof splits into `m = n`, where the null-space term is zero,
    and `m < n`, where the projector residual is contractive. -/
theorem firstOrder_twoTerm_coefficient_bound_with
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (b Deltab : Fin m -> Real)
    (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus)
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    firstOrderTwoTermCoefficientWith
        A Aplus DeltaA b Deltab <=
      dimensionFactor m n *
        max (hNorm2 H) 1 *
          underdeterminedCond2With A Aplus *
            vecNorm2 (rectMatMulVec Aplus b) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let h : Real := hNorm2 H
  let c : Real := underdeterminedCond2With A Aplus
  let M : Real := max h 1
  let base : Real := M * c * vecNorm2 x
  have hc : 0 <= c := by
    simpa [c] using Cond2With_nonneg A Aplus
  have hcx : 0 <= c * vecNorm2 x :=
    mul_nonneg hc (vecNorm2_nonneg x)
  have hhBase : h * c * vecNorm2 x <= base := by
    have hle := mul_le_mul_of_nonneg_right (le_max_left h 1) hcx
    simpa [base, M, mul_assoc] using hle
  have honeBase : c * vecNorm2 x <= base := by
    have hle := mul_le_mul_of_nonneg_right (le_max_right h 1) hcx
    simpa [base, M, mul_assoc] using hle
  have hdata := dataTerm_norm_le
    A DeltaA H Aplus b Deltab hRight hH hDeltaA hDeltab
  by_cases heq : m = n
  · subst n
    have hzero :=
      nullspaceTerm_eq_zero_of_square
        A Aplus DeltaA b hRight
    calc
      firstOrderTwoTermCoefficientWith
          A Aplus DeltaA b Deltab =
          vecNorm2 (dataTermWith
            Aplus DeltaA b Deltab) := by
        simp only [firstOrderTwoTermCoefficientWith, hzero,
          add_eq_right]
        simpa only [Pi.zero_apply] using! (vecNorm2_zero (n := m))
      _ <= c * vecNorm2 x + h * c * vecNorm2 x := by
        simpa [c, h, x, mul_assoc] using hdata
      _ <= base + base := add_le_add honeBase hhBase
      _ = 2 * base := by ring
      _ = dimensionFactor m m * M * c * vecNorm2 x := by
        rw [dimensionFactor_square]
        simp only [base]
        ring
      _ = dimensionFactor m m *
          max (hNorm2 H) 1 *
            underdeterminedCond2With A Aplus *
              vecNorm2 (rectMatMulVec Aplus b) := by
        rfl
  · have hlt : m < n := lt_of_le_of_ne hmn heq
    have hnull := nullspaceTerm_norm_le
      A DeltaA H Aplus b hRight hMP.domain_projection_symmetric
        hH hDeltaA
    calc
      firstOrderTwoTermCoefficientWith
          A Aplus DeltaA b Deltab <=
          h * c * vecNorm2 x +
            (c * vecNorm2 x + h * c * vecNorm2 x) := by
        exact add_le_add
          (by simpa [h, c, x, mul_assoc] using hnull)
          (by simpa [h, c, x, mul_assoc] using hdata)
      _ <= base + (base + base) :=
        add_le_add hhBase (add_le_add honeBase hhBase)
      _ = 3 * base := by ring
      _ = dimensionFactor m n * M * c * vecNorm2 x := by
        rw [dimensionFactor_of_lt hlt]
        simp only [base]
        ring
      _ = dimensionFactor m n *
          max (hNorm2 H) 1 *
            underdeterminedCond2With A Aplus *
              vecNorm2 (rectMatMulVec Aplus b) := by
        rfl

/-- The corresponding supplied-pseudoinverse bound for the first-order
    vector itself. -/
theorem firstOrder_norm_bound_with
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (b Deltab : Fin m -> Real)
    (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus)
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2 (firstOrderWith A Aplus DeltaA b Deltab) <=
      dimensionFactor m n *
        max (hNorm2 H) 1 *
          underdeterminedCond2With A Aplus *
            vecNorm2 (rectMatMulVec Aplus b) := by
  exact
    (firstOrder_norm_le_twoTerm_coefficient_with
      A Aplus DeltaA b Deltab).trans
    (firstOrder_twoTerm_coefficient_bound_with
      A DeltaA H Aplus b Deltab hmn hRight hMP hH hDeltaA hDeltab)

/-- A nonzero right-hand side gives a nonzero minimum-norm solution whenever
    the supplied pseudoinverse is a right inverse. -/
theorem base_norm_pos_with {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (b : Fin m -> Real)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hb : Not (b = 0)) :
    0 < vecNorm2 (rectMatMulVec Aplus b) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  have hAx : rectMatMulVec A x = b := by
    simpa [x] using base_system_with A Aplus b hRight
  have hx : Not (x = 0) := by
    intro hx0
    apply hb
    rw [<- hAx, hx0]
    ext i
    simp [rectMatMulVec]
  have hxnorm : Not (vecNorm2 x = 0) := by
    intro hzero
    apply hx
    funext i
    exact (vecNorm2_eq_zero_iff x).mp hzero i
  simpa [x] using
    lt_of_le_of_ne (vecNorm2_nonneg x) (Ne.symm hxnorm)

/-- Supplied-pseudoinverse relative first-order form of. -/
theorem firstOrder_relative_bound_with
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real) (b Deltab : Fin m -> Real)
    (eps : Real) (hmn : m <= n)
    (hRight : rectMatMul A Aplus = idMatrix m)
    (hMP : RectMoorePenrosePseudoinverse m n A Aplus)
    (hb : Not (b = 0))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2 (fun j => eps *
        firstOrderWith A Aplus DeltaA b Deltab j) /
        vecNorm2 (rectMatMulVec Aplus b) <=
      |eps| *
        (dimensionFactor m n *
          max (hNorm2 H) 1 *
            underdeterminedCond2With A Aplus) := by
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let firstOrder : Fin n -> Real :=
    firstOrderWith A Aplus DeltaA b Deltab
  let K : Real := dimensionFactor m n *
    max (hNorm2 H) 1 * underdeterminedCond2With A Aplus
  have hxpos : 0 < vecNorm2 x := by
    simpa [x] using base_norm_pos_with A Aplus b hRight hb
  have hfirst : vecNorm2 firstOrder <= K * vecNorm2 x := by
    simpa [firstOrder, K, x, mul_assoc] using
      firstOrder_norm_bound_with
        A DeltaA H Aplus b Deltab hmn hRight hMP hH hDeltaA hDeltab
  have hscaled : vecNorm2 (fun j => eps * firstOrder j) <=
      |eps| * (K * vecNorm2 x) := by
    rw [vecNorm2_smul]
    exact mul_le_mul_of_nonneg_left hfirst (abs_nonneg eps)
  change vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <= |eps| * K
  calc
    vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <=
        (|eps| * (K * vecNorm2 x)) / vecNorm2 x :=
      div_le_div_of_nonneg_right hscaled hxpos.le
    _ = |eps| * K := by
      field_simp [ne_of_gt hxpos]

/-- The canonical source first-order expression agrees with the existing
    equation first-order vector, now for a perturbed right-hand side. -/
theorem canonical_firstOrder_eq_firstOrder
    {m n : Nat}
    (A DeltaA : Fin m -> Fin n -> Real) (b Deltab : Fin m -> Real)
    (hdet : Not
      (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0)) :
    firstOrderWith
        A (undetAplusOfGramNonsingInv A) DeltaA b Deltab =
      seminormalConditionTransferFirstOrder A DeltaA b Deltab
        (undetGramNonsingInv A) := by
  let G_inv : Fin m -> Fin m -> Real := undetGramNonsingInv A
  let Aplus : Fin n -> Fin m -> Real := undetAplusOfGramNonsingInv A
  let x : Fin n -> Real := rectMatMulVec Aplus b
  let y : Fin m -> Real := matMulVec m G_inv b
  let z : Fin m -> Real := rectTransposeMulVec Aplus x
  let w : Fin n -> Real := rectTransposeMulVec DeltaA z
  have hRight : rectMatMul A Aplus = idMatrix m := by
    simpa [Aplus] using
      rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
        A hdet
  have hRightEntry : forall r i : Fin m,
      Finset.univ.sum (fun k : Fin n => A r k * Aplus k i) =
        if r = i then 1 else 0 := by
    intro r i
    have hri := congrFun (congrFun hRight r) i
    simpa [rectMatMul, idMatrix] using hri
  have hx : x = rectTransposeMulVec A y := by
    simpa [x, Aplus, y, G_inv, undetAplusOfGramNonsingInv] using
      rectMatMulVec_undetAplusOfGramInv A G_inv b
  have hyz : y = z := by
    ext i
    symm
    rw [show z = rectTransposeMulVec Aplus x by rfl, hx]
    unfold rectTransposeMulVec
    calc
      Finset.univ.sum (fun j : Fin n =>
          Aplus j i * Finset.univ.sum (fun r : Fin m => A r j * y r)) =
          Finset.univ.sum (fun j : Fin n =>
            Finset.univ.sum (fun r : Fin m =>
              Aplus j i * (A r j * y r))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = Finset.univ.sum (fun r : Fin m =>
          Finset.univ.sum (fun j : Fin n =>
            Aplus j i * (A r j * y r))) := by
        rw [Finset.sum_comm]
      _ = Finset.univ.sum (fun r : Fin m =>
          (Finset.univ.sum (fun j : Fin n => A r j * Aplus j i)) * y r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = Finset.univ.sum (fun r : Fin m =>
          (if r = i then 1 else 0) * y r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hRightEntry r i]
      _ = y i := by simp
  ext j
  change
    (w j - rectMatMulVec Aplus (rectMatMulVec A w) j) +
        rectMatMulVec Aplus
          (fun i => Deltab i - rectMatMulVec DeltaA x i) j =
      rectTransposeMulVec DeltaA y j -
          rectMatMulVec Aplus
            (rectMatMulVec A (rectTransposeMulVec DeltaA y)) j +
        rectMatMulVec Aplus
          (fun i => Deltab i - rectMatMulVec DeltaA x i) j
  rw [hyz]

/-- Canonical-Gram version of the two-term coefficient bound in the bound. -/
theorem firstOrder_twoTerm_coefficient_bound
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (hmn : m <= n)
    (hdet : Not
      (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    firstOrderTwoTermCoefficientWith
        A (undetAplusOfGramNonsingInv A) DeltaA b Deltab <=
      dimensionFactor m n *
        max (hNorm2 H) 1 *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A) *
            vecNorm2
              (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  exact firstOrder_twoTerm_coefficient_bound_with
    A DeltaA H (undetAplusOfGramNonsingInv A) b Deltab hmn
    (rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
      A hdet)
    (rect_moore_penrose_of_gram_det_ne_zero A hdet)
    hH hDeltaA hDeltab

/-- Canonical equation first-order vector bound. -/
theorem firstOrder_norm_bound
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (hmn : m <= n)
    (hdet : Not
      (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2
        (seminormalConditionTransferFirstOrder A DeltaA b Deltab
          (undetGramNonsingInv A)) <=
      dimensionFactor m n *
        max (hNorm2 H) 1 *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A) *
            vecNorm2
              (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  rw [<- canonical_firstOrder_eq_firstOrder
    A DeltaA b Deltab hdet]
  exact firstOrder_norm_bound_with
    A DeltaA H (undetAplusOfGramNonsingInv A) b Deltab hmn
    (rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
      A hdet)
    (rect_moore_penrose_of_gram_det_ne_zero A hdet)
    hH hDeltaA hDeltab

/-- canonical relative first-order form. -/
theorem firstOrder_relative_bound
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real) (eps : Real) (hmn : m <= n)
    (hdet : Not
      (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hb : Not (b = 0))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|) :
    vecNorm2
        (fun j => eps *
          seminormalConditionTransferFirstOrder A DeltaA b Deltab
            (undetGramNonsingInv A) j) /
        vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) <=
      |eps| *
        (dimensionFactor m n *
          max (hNorm2 H) 1 *
            underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) := by
  rw [<- canonical_firstOrder_eq_firstOrder
    A DeltaA b Deltab hdet]
  exact firstOrder_relative_bound_with
    A DeltaA H (undetAplusOfGramNonsingInv A) b Deltab eps hmn
    (rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
      A hdet)
    (rect_moore_penrose_of_gram_det_ne_zero A hdet)
    hb hH hDeltaA hDeltab

/--  with the exact finite endpoint: the displayed
    first-order coefficient is followed by the explicit
    `|eps|^2*C/||x||_2` fixed-radius remainder. -/
theorem relative_bound_with_fixed_radius_remainder
    {m n : Nat}
    (A DeltaA H : Fin m -> Fin n -> Real)
    (b Deltab : Fin m -> Real)
    (rho beta eps : Real) (hmn : m <= n)
    (hdet : Not
      (Matrix.det (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hdet_eps : Not
      (Matrix.det
        (rectGram (seminormalConditionTransferScaledMatrix A DeltaA eps) :
          Matrix (Fin m) (Fin m) Real) = 0))
    (hb : Not (b = 0))
    (hH : forall i j, 0 <= H i j)
    (hDeltaA : forall i j,
      |DeltaA i j| <= hadamardEnvelope A H i j)
    (hDeltab : forall i, |Deltab i| <= |b i|)
    (hrho : 0 <= rho) (hbeta : 0 <= beta) (heps : |eps| <= rho)
    (hG_eps_inv :
      frobNorm
        (undetGramNonsingInv
          (seminormalConditionTransferScaledMatrix A DeltaA eps)) <= beta) :
    vecNorm2
        (fun j =>
          perturbedSolution A DeltaA b Deltab
                (undetGramNonsingInv
                  (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps j -
            baseSolution A b
              (undetGramNonsingInv A) j) /
        vecNorm2
          (rectMatMulVec (undetAplusOfGramNonsingInv A) b) <=
      |eps| *
          (dimensionFactor m n *
            max (hNorm2 H) 1 *
              underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) +
        (|eps| ^ 2 *
            fixedRadiusCoefficient
              A DeltaA b Deltab (undetGramNonsingInv A) rho beta) /
          vecNorm2
            (rectMatMulVec (undetAplusOfGramNonsingInv A) b) := by
  let x : Fin n -> Real :=
    rectMatMulVec (undetAplusOfGramNonsingInv A) b
  let firstOrder : Fin n -> Real :=
    seminormalConditionTransferFirstOrder A DeltaA b Deltab
      (undetGramNonsingInv A)
  let remainder : Fin n -> Real :=
    exactRemainder A DeltaA b Deltab
      (undetGramNonsingInv A)
      (undetGramNonsingInv
        (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps
  let K : Real := dimensionFactor m n *
    max (hNorm2 H) 1 *
      underdeterminedCond2With A (undetAplusOfGramNonsingInv A)
  let C : Real := fixedRadiusCoefficient
    A DeltaA b Deltab (undetGramNonsingInv A) rho beta
  have hxpos : 0 < vecNorm2 x := by
    simpa [x] using
      base_norm_pos_with
        A (undetAplusOfGramNonsingInv A) b
        (rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
          A hdet) hb
  have hfirst :
      vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x <= |eps| * K := by
    simpa [firstOrder, x, K] using
      firstOrder_relative_bound
        A DeltaA H b Deltab eps hmn hdet hb hH hDeltaA hDeltab
  have hrem : vecNorm2 remainder <= |eps| ^ 2 * C := by
    simpa [remainder, C] using
      exactRemainder_vecNorm2_le_fixed_radius
        A DeltaA b Deltab (undetGramNonsingInv A)
        (undetGramNonsingInv
          (seminormalConditionTransferScaledMatrix A DeltaA eps))
        rho beta eps hrho hbeta heps hG_eps_inv
  have hExpansion :
      (fun j =>
        perturbedSolution A DeltaA b Deltab
              (undetGramNonsingInv
                (seminormalConditionTransferScaledMatrix A DeltaA eps)) eps j -
          baseSolution A b
            (undetGramNonsingInv A) j) =
        fun j => eps * firstOrder j + remainder j := by
    simpa [firstOrder, remainder] using
      exact_expansion_of_gram_det_ne_zero
        A DeltaA b Deltab eps hdet hdet_eps
  rw [hExpansion]
  change vecNorm2 (fun j => eps * firstOrder j + remainder j) /
      vecNorm2 x <= |eps| * K + (|eps| ^ 2 * C) / vecNorm2 x
  calc
    vecNorm2 (fun j => eps * firstOrder j + remainder j) / vecNorm2 x <=
        (vecNorm2 (fun j => eps * firstOrder j) + vecNorm2 remainder) /
          vecNorm2 x :=
      div_le_div_of_nonneg_right
        (vecNorm2_add_le (fun j => eps * firstOrder j) remainder) hxpos.le
    _ = vecNorm2 (fun j => eps * firstOrder j) / vecNorm2 x +
        vecNorm2 remainder / vecNorm2 x := by ring
    _ <= |eps| * K + (|eps| ^ 2 * C) / vecNorm2 x :=
      add_le_add hfirst (div_le_div_of_nonneg_right hrem hxpos.le)









































































end NumStability

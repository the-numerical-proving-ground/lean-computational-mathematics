import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.RectangularEquilibration.Part01
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.RectangularEquilibration.Part02
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.RectangularEquilibration.Part04
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Basic
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Basic
import ComputationalMathematics.Analysis.SingularValues.Basic
import ComputationalMathematics.Analysis.SingularValues.Realification
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve

namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-!
# Prose


-/

/-! ## The exact complementary range-projector norm on -/
/-- The nonnegative matrix `|A⁺| |A|` in the definition
`cond₂(A) = || |A⁺| |A| ||₂` on. The pseudoinverse is an
explicit argument so the definition can share the repository's existing
Penrose and full-column-rank APIs. -/
noncomputable def Cond2Matrix {m n : Nat}
    (A : Fin m → Fin n → Real) (Aplus : Fin n → Fin m → Real) :
    Fin n → Fin n → Real :=
  fun j k => ∑ i : Fin m, |Aplus j i| * |A i k|
/-- the page-385 componentwise condition number
`cond₂(A) = || |A⁺| |A| ||₂`. -/
noncomputable def leastSquaresCond2 {m n : Nat}
    (A : Fin m → Fin n → Real) (Aplus : Fin n → Fin m → Real) : Real :=
  complexMatrixOp2 (realRectToCMatrix (Cond2Matrix A Aplus))
/-- The specialization `cond₂(Aᵀ)` used in the page-385 column-scaling
discussion, written directly as
`|| |(A⁺)ᵀ| |Aᵀ| ||₂`. -/
noncomputable def Cond2Transpose {m n : Nat}
    (A : Fin m → Fin n → Real) (Aplus : Fin n → Fin m → Real) : Real :=
  complexMatrixOp2
    (realRectToCMatrix (fun i k : Fin m =>
      ∑ j : Fin n, |Aplus j i| * |A k j|))

/-! ## Column-scaling invariance of the componentwise bounds -/
noncomputable def ColumnUnscale {n : Nat} (d x : Fin n -> Real) :
    Fin n -> Real := fun j => (d j)⁻¹ * x j
noncomputable def ColumnScaledMajorant {m n : Nat}
    (E : Fin m -> Fin n -> Real) (d : Fin n -> Real) : Fin m -> Fin n -> Real :=
  RectRightScale E (fun j => |d j|)
noncomputable def ColumnScaledAplus {m n : Nat}
    (Aplus : Fin n -> Fin m -> Real) (d : Fin n -> Real) :
    Fin n -> Fin m -> Real :=
  RectLeftScale (fun j => (d j)⁻¹) Aplus
noncomputable def ColumnScaledGramInv {n : Nat}
    (G : Fin n -> Fin n -> Real) (d : Fin n -> Real) : Fin n -> Fin n -> Real :=
  fun j k => (d j)⁻¹ * G j k * (d k)⁻¹
/-- The page-385 quantity `cond₂(Aᵀ)` is exactly invariant when the columns of
`A` are scaled by a nonsingular real diagonal matrix and its pseudoinverse is
transformed contravariantly. -/
theorem cond2Transpose_column_scaling_invariant {m n : Nat}
    (A : Fin m → Fin n → Real) (Aplus : Fin n → Fin m → Real)
    (d : Fin n → Real) (hd : ∀ j, d j ≠ 0) :
    Cond2Transpose (RectRightScale A d)
        (ColumnScaledAplus Aplus d) =
      Cond2Transpose A Aplus := by
  unfold Cond2Transpose
  congr 1
  ext i k
  unfold realRectToCMatrix ColumnScaledAplus RectLeftScale
    RectRightScale
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_mul, abs_inv, abs_mul]
  calc
    (|d j|⁻¹ * |Aplus j i|) * (|A k j| * |d j|) =
        (|d j|⁻¹ * |d j|) * (|Aplus j i| * |A k j|) := by ring
    _ = |Aplus j i| * |A k j| := by
      rw [inv_mul_cancel₀ (abs_ne_zero.mpr (hd j))]
      ring
theorem column_scaling_data_majorant_invariant {m n : Nat}
    (E : Fin m -> Fin n -> Real) (f : Fin m -> Real)
    (y d : Fin n -> Real) (hd : forall j, d j ≠ 0) :
    lsComponentwiseDataMajorant (ColumnScaledMajorant E d) f
        (ColumnUnscale d y) =
      lsComponentwiseDataMajorant E f y := by
  funext i
  unfold lsComponentwiseDataMajorant ColumnScaledMajorant
    ColumnUnscale RectRightScale rectMatMulVec absVec
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_mul, abs_inv, mul_assoc, ← mul_assoc (|d j|)]
  rw [mul_inv_cancel₀ (abs_ne_zero.mpr (hd j))]
  ring
theorem column_scaling_transpose_majorant {m n : Nat}
    (E : Fin m -> Fin n -> Real) (s : Fin m -> Real) (d : Fin n -> Real) :
    lsComponentwiseTransposeMajorant (ColumnScaledMajorant E d) s =
      fun j => |d j| * lsComponentwiseTransposeMajorant E s j := by
  funext j
  unfold lsComponentwiseTransposeMajorant ColumnScaledMajorant
    RectRightScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem column_scaling_projection_invariant {m n : Nat}
    (A : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (d : Fin n -> Real) (hd : forall j, d j ≠ 0) :
    lsAugmentedProjectionBlock (RectRightScale A d)
        (ColumnScaledAplus Aplus d) =
      lsAugmentedProjectionBlock A Aplus := by
  ext i k
  unfold lsAugmentedProjectionBlock rectMatMulVec RectRightScale
    ColumnScaledAplus RectLeftScale
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd j]
/-- Exact column-scaling invariance of the printed residual majorant
when `E = |A|` is scaled along with the data. -/
theorem column_scaling_invariant {m n : Nat}
    (A E : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (f s : Fin m -> Real) (y d : Fin n -> Real)
    (hd : forall j, d j ≠ 0) :
    lsAugmentedMajorant (RectRightScale A d)
        (ColumnScaledAplus Aplus d)
        (lsComponentwiseDataMajorant (ColumnScaledMajorant E d) f
          (ColumnUnscale d y))
        (lsComponentwiseTransposeMajorant (ColumnScaledMajorant E d) s) =
      lsAugmentedMajorant A Aplus
        (lsComponentwiseDataMajorant E f y)
        (lsComponentwiseTransposeMajorant E s) := by
  rw [column_scaling_data_majorant_invariant E f y d hd,
    column_scaling_transpose_majorant E s d]
  funext i
  unfold lsAugmentedMajorant
  rw [column_scaling_projection_invariant A Aplus d hd]
  unfold ColumnScaledAplus RectLeftScale
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_mul, abs_inv]
  calc
    |d j|⁻¹ * |Aplus j i| * (|d j| *
        lsComponentwiseTransposeMajorant E s j) =
        (|d j|⁻¹ * |d j|) *
          (|Aplus j i| * lsComponentwiseTransposeMajorant E s j) := by ring
    _ = |Aplus j i| * lsComponentwiseTransposeMajorant E s j := by
      rw [inv_mul_cancel₀ (abs_ne_zero.mpr (hd j))]
      ring
/-- Exact covariance of the printed solution majorant: its `j`th
component is multiplied by `|d_j|^{-1}`, exactly matching the coordinate
change `y -> D^{-1} y`. -/
theorem column_scaling_covariant {m n : Nat}
    (E : Fin m -> Fin n -> Real) (Aplus : Fin n -> Fin m -> Real)
    (G : Fin n -> Fin n -> Real) (f s : Fin m -> Real)
    (y d : Fin n -> Real) (hd : forall j, d j ≠ 0) :
    constrainedLeastSquaresLsAugmentedMajorant (ColumnScaledAplus Aplus d)
        (ColumnScaledGramInv G d)
        (lsComponentwiseDataMajorant (ColumnScaledMajorant E d) f
          (ColumnUnscale d y))
        (lsComponentwiseTransposeMajorant (ColumnScaledMajorant E d) s) =
      fun j => |(d j)⁻¹| *
        constrainedLeastSquaresLsAugmentedMajorant Aplus G
          (lsComponentwiseDataMajorant E f y)
          (lsComponentwiseTransposeMajorant E s) j := by
  rw [column_scaling_data_majorant_invariant E f y d hd,
    column_scaling_transpose_majorant E s d]
  funext j
  unfold constrainedLeastSquaresLsAugmentedMajorant ColumnScaledAplus
    ColumnScaledGramInv RectLeftScale rectMatMulVec matMulVec
    absMatrixRect absMatrix
  rw [abs_inv]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_inv]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [abs_mul, abs_mul, abs_inv, abs_inv]
    calc
      (|d j|⁻¹ * |G j k| * |d k|⁻¹) *
          (|d k| * lsComponentwiseTransposeMajorant E s k) =
          |d j|⁻¹ * |G j k| *
            (|d k|⁻¹ * |d k|) *
              lsComponentwiseTransposeMajorant E s k := by ring
      _ = |d j|⁻¹ *
          (|G j k| * lsComponentwiseTransposeMajorant E s k) := by
        rw [inv_mul_cancel₀ (abs_ne_zero.mpr (hd k))]
        ring

/-! ## The page-388 Van der Sluis instantiation -/
/-- if `B` is obtained by
scaling every column of full-column-rank `A` to unit 2-norm, then
`kappa_2(B) <= sqrt(n) min_F kappa_2(A F)`.

The pseudoinverse-side matrix remains explicit, as in the repository's exact
 API; `hleft` says it is the full-column left inverse. -/
theorem van_der_sluis_column_normalization {m n : Nat}
    (hn : 0 < n) (A : Fin m -> Fin n -> Real)
    (Aplus : Fin n -> Fin m -> Real)
    (hleft : forall i j : Fin n,
      (∑ k : Fin m, Aplus i k * A k j) = if i = j then 1 else 0) :
    exists mu : Real,
      IsLeast (Op2RightScaledCondSet A Aplus) mu /\
      Op2RightScaledCond A Aplus
          (ColumnEquilibratingScale2 A)
          (fun j => RectColumnNorm2 A j) <=
        Real.sqrt (n : Real) * mu :=
  p2_column_equilibration_exists_min_right_scalings_of_rect_left_inverse
    hn A Aplus hleft

/-! ## A genuine sufficient condition for the negative lambda-star branch -/

end NumStability

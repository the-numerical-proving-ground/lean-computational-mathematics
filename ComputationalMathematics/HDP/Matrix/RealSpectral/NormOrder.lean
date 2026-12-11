import ComputationalMathematics.HDP.Matrix.RealSpectral.SpectralOrder
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean operator norm and scalar PSD bounds

For a real symmetric matrix in positive dimension, bounding its Euclidean
operator norm by any real number is equivalent to bounding the matrix between
the corresponding negative and positive scalar identities in PSD order.
Negative thresholds are retained; the zero-dimensional case is not asserted.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace NumStability.HDP.Matrix.RealSpectral

/-- The quadratic form written as a double coordinate sum. -/
private def coordinateQuadratic {n : ℕ} (A : RealMatrix n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

private lemma coordinateQuadratic_eq_native {n : ℕ} (A : RealMatrix n) (v : Fin n → ℝ) :
    coordinateQuadratic A v = NumStability.realMatrixQuadraticForm A (WithLp.toLp 2 v) := by
  change (∑ i, ∑ j, v i * A i j * v j) =
    ∑ i, v i * (∑ j, A i j * v j)
  simp only [Finset.mul_sum, mul_assoc]


private lemma coordinateQuadratic_scalar {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    coordinateQuadratic (t • (1 : RealMatrix n)) v = t * ∑ i, v i ^ 2 := by
  simp [coordinateQuadratic, Matrix.one_apply, Finset.mul_sum, mul_comm, mul_left_comm, pow_two]

private lemma coordinateQuadratic_sub {n : ℕ} (A B : RealMatrix n) (v : Fin n → ℝ) :
    coordinateQuadratic (A-B) v = coordinateQuadratic A v - coordinateQuadratic B v := by
  simp [coordinateQuadratic, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma coordinateSumSquares_eq_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, v i ^ 2) = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma coordinateQuadratic_abs_le_norm {n : ℕ} (A : RealMatrix n) (v : Fin n → ℝ) :
    |coordinateQuadratic A v| ≤ NumStability.realMatrixOperatorNorm A * ∑ i, v i ^ 2 := by
  let x := WithLp.toLp 2 v
  rw [coordinateQuadratic_eq_native, coordinateSumSquares_eq_norm_sq]
  calc
    |NumStability.realMatrixQuadraticForm A x|
      ≤ ‖Matrix.toEuclideanLin A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (NumStability.realMatrixOperatorNorm A * ‖x‖) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact ContinuousLinearMap.le_opNorm (NumStability.realMatrixContinuousLinearMap A) x
    _ = NumStability.realMatrixOperatorNorm A * ‖x‖ ^ 2 := by ring

/-- A real symmetric matrix has Euclidean operator norm at most `t` exactly
when it lies between `-t I` and `t I` in PSD order, in positive dimension. -/
theorem norm_le_iff_scalar_bounds {n : ℕ} (hn : 0<n) (A : RealMatrix n) (hA : RawSymmetric A) (t : ℝ) :
    NumStability.realMatrixOperatorNorm A ≤ t ↔
      RawLE ((-t) • (1 : RealMatrix n)) A ∧ RawLE A (t • (1 : RealMatrix n)) := by
  constructor
  · intro ht
    have hb (v : Fin n → ℝ) : |coordinateQuadratic A v| ≤ t * ∑ i, v i ^ 2 :=
      (coordinateQuadratic_abs_le_norm A v).trans (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    constructor
    · refine ⟨?_,?_⟩
      · intro i j
        simp [Matrix.sub_apply, Matrix.one_apply, hA i j, eq_comm]
      · intro v
        change 0 ≤ coordinateQuadratic (A-(-t) • (1 : RealMatrix n)) v
        rw [coordinateQuadratic_sub,coordinateQuadratic_scalar]
        have hl := (abs_le.mp (hb v)).1
        linarith
    · refine ⟨?_,?_⟩
      · intro i j
        simp [Matrix.sub_apply, Matrix.one_apply, hA i j, eq_comm]
      · intro v
        change 0 ≤ coordinateQuadratic (t • (1 : RealMatrix n)-A) v
        rw [coordinateQuadratic_sub,coordinateQuadratic_scalar]
        exact sub_nonneg.mpr (le_trans (le_abs_self _) (hb v))
  · rintro ⟨hlo,hhi⟩
    have hherm : A.IsHermitian := by
      apply Matrix.IsHermitian.ext_iff.mpr
      intro i j
      simpa using hA j i
    obtain ⟨_,x,hx,heq,_⟩ := NumStability.symmetricRealMatrixOperatorNorm_quadratic_characterization hn A hherm
    have hl := hlo.2 (fun i => x i)
    have hu := hhi.2 (fun i => x i)
    change 0 ≤ coordinateQuadratic (A-(-t) • (1 : RealMatrix n)) (fun i => x i) at hl
    change 0 ≤ coordinateQuadratic (t • (1 : RealMatrix n)-A) (fun i => x i) at hu
    rw [coordinateQuadratic_sub,coordinateQuadratic_scalar,coordinateQuadratic_eq_native,coordinateSumSquares_eq_norm_sq] at hl hu
    have hxx : WithLp.toLp 2 (fun i => x i)=x := rfl
    rw [hxx,hx] at hl hu
    simp only [one_pow,mul_one] at hl hu
    rw [←heq]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
end NumStability.HDP.Matrix.RealSpectral

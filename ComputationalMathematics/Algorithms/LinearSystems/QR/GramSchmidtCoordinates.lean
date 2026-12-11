import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic

/-!
# Coordinate formulas for real Gram–Schmidt

The ordered residual recurrence on the entries of a real rectangular matrix
agrees with Mathlib's Gram–Schmidt recursion, including zero residuals.
-/

open scoped BigOperators RealInnerProductSpace

noncomputable section
namespace NumStability.GramSchmidtCoordinates

/-- The ordered Gram–Schmidt residual, calculated using only matrix entries
and earlier residuals. The sum is indexed by the columns preceding `j`. -/
def residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m → ℝ :=
  fun i =>
    A i j - ∑ k ∈ (Finset.Iio j).attach,
      ((∑ r, residual A k.val r * A r j) / (∑ r, residual A k.val r ^ 2)) *
        residual A k.val i
termination_by j.val
decreasing_by
  all_goals
    change k.val < j
    exact Finset.mem_Iio.mp k.property

/-- The rectangular matrix of normalized residuals. Division in `ℝ` gives
the zero column when its residual vanishes. -/
def normalized {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => residual A j i / Real.sqrt (∑ r, residual A j r ^ 2)

/-- The coordinate recurrence agrees with the inner-product formulation on
the actual Euclidean columns of the input matrix. -/
theorem residual_eq_gramSchmidt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (i : Fin m) :
    residual A j i =
      InnerProductSpace.gramSchmidt ℝ
        (fun k => (WithLp.toLp 2 fun r => A r k : EuclideanSpace ℝ (Fin m))) j i := by
  classical
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun k => WithLp.toLp 2 fun r => A r k
  let coord (i : Fin m) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  change residual A j i = coord i (InnerProductSpace.gramSchmidt ℝ col j)
  revert i
  apply wellFounded_lt.induction j
  intro j ih i
  rw [residual, InnerProductSpace.gramSchmidt_def, map_sub, map_sum]
  rw [Finset.sum_attach _ (fun k =>
    ((∑ r, residual A k r * A r j) / (∑ r, residual A k r ^ 2)) * residual A k i)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h (r : Fin m) : residual A k r =
      InnerProductSpace.gramSchmidt ℝ col k r :=
    ih k (Finset.mem_Iio.mp hk) r
  simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, map_smul,
    smul_eq_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.inner_apply,
    h]
  change _ = (∑ r, A r j * InnerProductSpace.gramSchmidt ℝ col k r) / _ * _
  simp only [mul_comm (A _ j)]
  rfl

/-- Taking coordinates after Mathlib's normalization gives precisely the
entrywise normalization formula, even for deficient input matrices. -/
theorem normalized_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    normalized A i j =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k => (WithLp.toLp 2 fun r => A r k : EuclideanSpace ℝ (Fin m))) j i := by
  unfold normalized InnerProductSpace.gramSchmidtNormed
  rw [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [EuclideanSpace.norm_eq]
  simp only [residual_eq_gramSchmidt, Real.norm_eq_abs, sq_abs]
  rfl

end NumStability.GramSchmidtCoordinates

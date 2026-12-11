import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidtCoordinates
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.GaussianQR

/-!
# Coordinate formulas for Gaussian Gram–Schmidt sampling

The actual Gaussian sampler is characterized by its finite recurrence and
fixed determinant repair on the independent-column branch.
-/

open scoped BigOperators

noncomputable section
namespace NumStability.HDP.Geometry.SpecialOrthogonal.GaussianQR

open NumStability.GramSchmidtCoordinates
open NumStability.HDP.Matrix.GaussianQR (Mat IndependentColumns Q rawQ)

theorem rawQ_eq_normalized {n : ℕ} (A : Mat n) : rawQ A = normalized A := by
  ext i j
  exact (normalized_apply A i j).symm

/-- All squared residual lengths in the coordinate formula are strictly
positive when the input columns are independent. -/
theorem residual_sum_sq_pos_of_independentColumns {n : ℕ} {A : Mat n}
    (hA : IndependentColumns A) (j : Fin n) :
    0 < ∑ i, residual A j i ^ 2 := by
  let v := InnerProductSpace.gramSchmidt ℝ
    (NumStability.HDP.RealSubspace.MatrixImage.columns n n A) j
  have hv : v ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero j hA
  rw [show (∑ i, residual A j i ^ 2) = ‖v‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [residual_eq_gramSchmidt, Real.norm_eq_abs, sq_abs]
    rfl]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- For independent input columns, the sampler applies the same fixed right
reflection exactly when the normalized recurrence has determinant other
than one. Dependent inputs are covered by `sample_of_dependentColumns`. -/
theorem sample_val_of_independentColumns {n : ℕ} (hn : 0 < n) {A : Mat n}
    (hA : IndependentColumns A) :
    (sample n hn A).val =
      if (normalized A).det = 1 then normalized A
      else normalized A * Frobenius.reflectionMatrix n hn := by
  rw [sample, Frobenius.orientationRepair_val]
  change (if (Q A : Mat n).det = 1 then (Q A : Mat n)
    else (Q A : Mat n) * Frobenius.reflectionMatrix n hn) = _
  rw [NumStability.HDP.Matrix.GaussianQR.Q_coe_of_independentColumns hA, rawQ_eq_normalized]

open Classical in
/-- The coordinate factor of a square matrix, with identity fallback whenever
the input columns are dependent. -/
def coordinateFactor {n : ℕ} (A : Mat n) : Mat n :=
  if IndependentColumns A then normalized A else 1

theorem coordinateFactor_eq_Q {n : ℕ} (A : Mat n) :
    coordinateFactor A = (Q A : Mat n) := by
  classical
  by_cases hA : IndependentColumns A
  · simp only [coordinateFactor, ite_eq_left hA,
      NumStability.HDP.Matrix.GaussianQR.Q_coe_of_independentColumns hA, rawQ_eq_normalized]
  · simp only [coordinateFactor, ite_eq_right hA,
      NumStability.HDP.Matrix.GaussianQR.Q_of_dependentColumns hA]
    rfl

/-- The matrix computed by the coordinate sampler before equipping it with its
special-orthogonal membership proof. -/
def coordinateSampleValue (n : ℕ) (hn : 0 < n) (A : Mat n) : Mat n :=
  if (coordinateFactor A).det = 1 then coordinateFactor A
  else coordinateFactor A * Frobenius.reflectionMatrix n hn

theorem coordinateSampleValue_eq_sample_val (n : ℕ) (hn : 0 < n) (A : Mat n) :
    coordinateSampleValue n hn A = (sample n hn A).val := by
  rw [coordinateSampleValue, coordinateFactor_eq_Q, sample, Frobenius.orientationRepair_val]
  rfl

theorem coordinateSampleValue_mem (n : ℕ) (hn : 0 < n) (A : Mat n) :
    coordinateSampleValue n hn A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [coordinateSampleValue_eq_sample_val]
  exact (sample n hn A).property

/-- The explicit coordinate sampler with its value in the actual group. -/
def coordinateSample (n : ℕ) (hn : 0 < n) (A : Mat n) : Frobenius.SpecialOrthogonal n :=
  ⟨coordinateSampleValue n hn A, coordinateSampleValue_mem n hn A⟩

theorem coordinateSample_eq_sample (n : ℕ) (hn : 0 < n) :
    coordinateSample n hn = sample n hn := by
  funext A
  exact Subtype.ext (coordinateSampleValue_eq_sample_val n hn A)

end NumStability.HDP.Geometry.SpecialOrthogonal.GaussianQR

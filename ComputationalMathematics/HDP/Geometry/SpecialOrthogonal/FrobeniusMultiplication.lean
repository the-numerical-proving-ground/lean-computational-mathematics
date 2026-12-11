import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusInnerProduct

/-!
# Orthogonal multiplication preserves the actual Frobenius inner product

All formulas use the existing unnormalized Frobenius norm and inner product.
The matrix identities apply in every finite dimension, including zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication
open OrthogonalLinearization

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n

theorem inner_mul_left {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X Y : Mat n) :
    inner ℝ (A * X) (A * Y) = inner ℝ X Y := by
  have hleft : A.transpose * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  rw [FrobeniusInnerProduct.inner_matrix_eq_trace,
    FrobeniusInnerProduct.inner_matrix_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc X.transpose A.transpose (A * Y),
    ← Matrix.mul_assoc A.transpose A Y, hleft, one_mul]

theorem inner_mul_right {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X Y : Mat n) :
    inner ℝ (X * A) (Y * A) = inner ℝ X Y := by
  have hright : A * A.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
  rw [FrobeniusInnerProduct.inner_matrix_eq_trace,
    FrobeniusInnerProduct.inner_matrix_eq_trace, Matrix.transpose_mul]
  calc
    Matrix.trace ((A.transpose * X.transpose) * (Y * A)) =
        Matrix.trace ((A.transpose * (X.transpose * Y)) * A) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A * (A.transpose * (X.transpose * Y))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (X.transpose * Y) := by
      rw [← Matrix.mul_assoc, hright, one_mul]

theorem norm_mul_left {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n) :
    ‖A * X‖ = ‖X‖ := by
  have hsq : ‖A * X‖ ^ 2 = ‖X‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using inner_mul_left A hA X X
  nlinarith [norm_nonneg (A * X), norm_nonneg X]

theorem norm_mul_right {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n) :
    ‖X * A‖ = ‖X‖ := by
  have hsq : ‖X * A‖ ^ 2 = ‖X‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using inner_mul_right A hA X X
  nlinarith [norm_nonneg (X * A), norm_nonneg X]

/-- Left multiplication, bundled on the existing Frobenius normed space. -/
def mulLeftLinearIsometry {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Mat n →ₗᵢ[ℝ] Mat n :=
  { LinearMap.mulLeft ℝ A with norm_map' := norm_mul_left A hA }

/-- Right multiplication, bundled on the same Frobenius normed space. -/
def mulRightLinearIsometry {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Mat n →ₗᵢ[ℝ] Mat n :=
  { LinearMap.mulRight ℝ A with norm_map' := norm_mul_right A hA }

theorem inner_conjugate {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X Y : Mat n) :
    inner ℝ (A * X * A.transpose) (A * Y * A.transpose) = inner ℝ X Y := by
  have ht : A.transpose ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  rw [inner_mul_right A.transpose ht, inner_mul_left A hA]

end NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication

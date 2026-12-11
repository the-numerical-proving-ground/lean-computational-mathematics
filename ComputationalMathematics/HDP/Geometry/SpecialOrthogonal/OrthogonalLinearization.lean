import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-! Real-linear orthogonality constraint, its skew kernel and symmetric range. -/
noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLinearization

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The actual real-linear map X ↦ AᵀX+XᵀA, built from existing matrix maps. -/
def orthogonalityLinearization {n : ℕ} (A : Mat n) : Mat n →ₗ[ℝ] Mat n :=
  LinearMap.mulLeft ℝ A.transpose +
    (LinearMap.mulRight ℝ A).comp
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

@[simp] theorem orthogonalityLinearization_apply {n : ℕ} (A X : Mat n) :
    orthogonalityLinearization A X = A.transpose * X + X.transpose * A := rfl

/-- The linearization takes its values in the actual symmetric matrices. -/
theorem linearization_symmetric {n : ℕ} (A X : Mat n) :
    (orthogonalityLinearization A X).transpose = orthogonalityLinearization A X := by
  simp only [orthogonalityLinearization_apply, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact add_comm _ _

/-- This kernel test itself needs no orthogonality hypothesis. -/
theorem kernel_iff_transpose_mul_skew {n : ℕ} (A X : Mat n) :
    orthogonalityLinearization A X = 0 ↔
      (A.transpose * X).transpose = -(A.transpose * X) := by
  rw [orthogonalityLinearization_apply, Matrix.transpose_mul,
    Matrix.transpose_transpose, eq_neg_iff_add_eq_zero]
  exact add_eq_zero_comm

/-- Actual orthogonal-group membership supplies AᵀA=I. -/
theorem linearization_mul {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (K : Mat n) :
    orthogonalityLinearization A (A * K) = K + K.transpose := by
  have hleft : A.transpose * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  rw [orthogonalityLinearization_apply, Matrix.transpose_mul,
    ← Matrix.mul_assoc A.transpose A K, hleft, one_mul,
    Matrix.mul_assoc K.transpose A.transpose A, hleft, mul_one]

/-- Reconstruction uses the other actual orthogonality identity AAᵀ=I. -/
theorem reconstruct_from_transpose_mul {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n) :
    A * (A.transpose * X) = X := by
  have hright : A * A.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
  rw [← Matrix.mul_assoc, hright, one_mul]

/-- The canonical kernel factor is K=AᵀX, with both required identities. -/
theorem canonical_skew_factor {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n)
    (hX : orthogonalityLinearization A X = 0) :
    (A.transpose * X).transpose = -(A.transpose * X) ∧
      X = A * (A.transpose * X) := by
  exact ⟨(kernel_iff_transpose_mul_skew A X).mp hX,
    (reconstruct_from_transpose_mul A hA X).symm⟩

/-- Kernel membership is exactly a left translate of a genuine skew matrix. -/
theorem kernel_iff_exists_skew_factor {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n) :
    orthogonalityLinearization A X = 0 ↔
      ∃ K : Mat n, K.transpose = -K ∧ X = A * K := by
  constructor
  · intro hX
    exact ⟨A.transpose * X, canonical_skew_factor A hA X hX⟩
  · rintro ⟨K, hK, rfl⟩
    rw [linearization_mul A hA K, hK, add_neg_cancel]

/-- Any such factor is necessarily the canonical AᵀX. -/
theorem skew_factor_unique {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X K : Mat n)
    (hX : X = A * K) : K = A.transpose * X := by
  have hleft : A.transpose * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  rw [hX, ← Matrix.mul_assoc, hleft, one_mul]

/-- Every symmetric S has the explicit preimage X=(1/2)•(A*S). -/
theorem symmetric_preimage {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (S : Mat n)
    (hS : S.transpose = S) :
    orthogonalityLinearization A ((1 / 2 : ℝ) • (A * S)) = S := by
  rw [map_smul, linearization_mul A hA S, hS]
  ext i j
  change (1 / 2 : ℝ) * (S i j + S i j) = S i j
  ring

/-- The full range is exactly the space of symmetric matrices. -/
theorem mem_range_iff_symmetric {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (S : Mat n) :
    S ∈ LinearMap.range (orthogonalityLinearization A) ↔ S.transpose = S := by
  constructor
  · rintro ⟨X, rfl⟩
    exact linearization_symmetric A X
  · intro hS
    exact ⟨(1 / 2 : ℝ) • (A * S), symmetric_preimage A hA S hS⟩

/-- The same kernel characterization on the actual bundled orthogonal group. -/
theorem orthogonal_group_kernel_iff {n : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) (X : Mat n) :
    orthogonalityLinearization A.val X = 0 ↔
      ∃ K : Mat n, K.transpose = -K ∧ X = A.val * K :=
  kernel_iff_exists_skew_factor A.val A.property X

/-- The actual bundled-group symmetric preimage retains the explicit formula. -/
theorem orthogonal_group_symmetric_preimage {n : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) (S : Mat n) (hS : S.transpose = S) :
    orthogonalityLinearization A.val ((1 / 2 : ℝ) • (A.val * S)) = S :=
  symmetric_preimage A.val A.property S hS

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLinearization

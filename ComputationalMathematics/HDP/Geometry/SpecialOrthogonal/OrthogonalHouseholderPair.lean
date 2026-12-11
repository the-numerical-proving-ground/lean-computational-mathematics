import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusGeometry
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLinearization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Actual SO paths for pairs of Householder matrices

A unit real Euclidean normal u defines the literal matrix I-2uu^T. Its rank-one
projection identity proves orthogonality, and the pinned matrix determinant
lemma proves determinant minus one. Thus a pair is an actual point of the
existing Frobenius.SpecialOrthogonal carrier. The pair map is continuous in
the actual matrix/subtype topology. A path of unit normals on the genuine
sphere gives an actual SO path from identity to the pair, in dimension >=2.
No connectedness or exponential-surjectivity conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderPair
open OrthogonalLinearization Frobenius

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra

private def rankOneMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Mat n :=
  Matrix.vecMulVec (fun i => u i) (fun i => u i)

/-- The actual real Householder matrix in Euclidean coordinates. -/
def householderMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Mat n :=
  1 - (2 : ℝ) • rankOneMatrix u

theorem householderMatrix_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    householderMatrix u i j = (1 : Mat n) i j - 2 * u i * u j := by
  simp only [householderMatrix, rankOneMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Unit Euclidean normal means literal unnormalized sum of coordinate squares one. -/
theorem unit_coordinates_dot_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (fun i => u i) ⬝ᵥ (fun i => u i) = 1 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow] at h
  have hs : (∑ i : Fin n, (u i) ^ 2) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  simpa only [dotProduct, pow_two] using hs

private theorem rankOneMatrix_mul_self {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    rankOneMatrix u * rankOneMatrix u = rankOneMatrix u := by
  unfold rankOneMatrix
  rw [Matrix.vecMulVec_mul_vecMulVec, unit_coordinates_dot_self u hu, one_smul]

theorem householderMatrix_transpose {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (householderMatrix u).transpose = householderMatrix u := by
  simp only [householderMatrix, rankOneMatrix, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

theorem householderMatrix_mul_self {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    householderMatrix u * householderMatrix u = 1 := by
  have hp := rankOneMatrix_mul_self u hu
  simp only [householderMatrix, two_smul, sub_mul, mul_sub, mul_one, one_mul,
    add_mul, mul_add, hp]
  abel

theorem householderMatrix_mem_orthogonalGroup {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    householderMatrix u ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  rw [householderMatrix_transpose, householderMatrix_mul_self u hu]

/-- The pinned matrix determinant lemma computes det(I-2uu^T) exactly. -/
theorem householderMatrix_det {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (householderMatrix u).det = -1 := by
  have heq : householderMatrix u = 1 +
      Matrix.replicateCol Unit (fun i => (-2 : ℝ) * u i) *
        Matrix.replicateRow Unit (fun i => u i) := by
    ext i j
    simp only [householderMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique]
    ring
  rw [heq, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hs : (∑ i : Fin n, u i * ((-2 : ℝ) * u i)) =
      (-2 : ℝ) * ((fun i => u i) ⬝ᵥ (fun i => u i)) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change 1 + (∑ i : Fin n, u i * ((-2 : ℝ) * u i)) = -1
  rw [hs, unit_coordinates_dot_self u hu]
  norm_num

/-- This is continuity in the existing matrix topology; no alternate carrier. -/
theorem householderMatrix_continuous (n : ℕ) :
    Continuous (householderMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  simpa only [householderMatrix_apply] using!
    (continuous_const.sub
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)).mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)))

theorem householderPair_mem_specialOrthogonalGroup {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householderMatrix u * householderMatrix v ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · exact (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem
      (householderMatrix_mem_orthogonalGroup u hu) (householderMatrix_mem_orthogonalGroup v hv)
  · rw [Matrix.det_mul, householderMatrix_det u hu, householderMatrix_det v hv]
    norm_num

/-- A pair of unit-normal Householder reflections is an actual SO point. -/
def householderPair {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : SpecialOrthogonal n :=
  ⟨householderMatrix u * householderMatrix v, householderPair_mem_specialOrthogonalGroup u v hu hv⟩

@[simp] theorem householderPair_val {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (householderPair u v hu hv).val = householderMatrix u * householderMatrix v := rfl

@[simp] theorem householderPair_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    householderPair u u hu hu = 1 := by
  apply Subtype.ext
  exact householderMatrix_mul_self u hu

/-- Continuous variation of the second normal on the genuine unit sphere
lands in the actual determinant-one matrix carrier. -/
theorem continuous_householderPair_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    Continuous (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      householderPair u v.val hu (by simpa only [mem_sphere_zero_iff_norm] using v.property)) := by
  apply Continuous.subtype_mk
  exact continuous_const.mul ((householderMatrix_continuous n).comp continuous_subtype_val)

/-- Genuine sphere path-connectedness gives an actual SO path for each
reflection pair, with no SO connectedness hypothesis. -/
theorem joined_one_householderPair {n : ℕ} (hn : 2 ≤ n)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Joined (1 : SpecialOrthogonal n) (householderPair u v hu hv) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  have hs := isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n))
    (show (0 : ℝ) ≤ 1 by norm_num)
  have hsu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using hu
  have hsv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using hv
  obtain ⟨γ⟩ := (hs.joinedIn u hsu v hsv).joined_subtype
  have hp := γ.map (continuous_householderPair_right u hu)
  have hj : Joined (householderPair u u hu hu) (householderPair u v hu hv) := ⟨hp⟩
  simpa only [householderPair_self] using hj

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderPair

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Coordinate projections in finite real Euclidean spaces

Coordinate masking, coordinate projection matrix/action/rank, first-coordinate blocks.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators NNReal ENNReal
namespace NumStability.EuclideanProjection

/-- The actual Euclidean coordinate projection, retaining the ambient carrier. -/
def coordinateMask {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i∈I then x i else 0)

/-- Coordinate projection commutes with subtraction. -/
lemma coordinateMask_sub {n : ℕ} (I : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    coordinateMask I (x-y)=coordinateMask I x-coordinateMask I y := by
  ext i
  by_cases hi : i∈I <;> simp [coordinateMask,hi]

/-- The squared projection norm is the sum of the selected squared coordinates. -/
lemma coordinateMask_norm_sq {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordinateMask I x‖^2=∑ i ∈ I,x i^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coordinateMask,Real.norm_eq_abs,sq_abs]

/-- Coordinate projection contracts the Euclidean norm. -/
lemma coordinateMask_norm_le {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordinateMask I x‖≤‖x‖ := by
  have hs : ‖coordinateMask I x‖^2≤‖x‖^2 := by
    rw [coordinateMask_norm_sq, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs,sq_abs] using
      (Finset.sum_le_univ_sum_of_nonneg (s:=I) (fun i : Fin n =>sq_nonneg (x i)))
  nlinarith [norm_nonneg (coordinateMask I x),norm_nonneg x]

/-- The actual coordinate orthogonal projection matrix. -/
def coordinateProjectionMatrix {n : ℕ} (I : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i∈I then 1 else 0)

/-- A coordinate projection matrix is symmetric. -/
lemma coordinateProjectionMatrix_transpose {n : ℕ} (I : Finset (Fin n)) :
    (coordinateProjectionMatrix I).transpose=coordinateProjectionMatrix I := by
  simp [coordinateProjectionMatrix]

/-- A coordinate projection matrix is idempotent. -/
lemma coordinateProjectionMatrix_sq {n : ℕ} (I : Finset (Fin n)) :
    coordinateProjectionMatrix I * coordinateProjectionMatrix I=coordinateProjectionMatrix I := by
  rw [coordinateProjectionMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i∈I <;> simp [hi]

/-- A coordinate projection has rank equal to the size of its coordinate block. -/
lemma coordinateProjectionMatrix_rank {n : ℕ} (I : Finset (Fin n)) :
    (coordinateProjectionMatrix I).rank=I.card := by
  classical
  rw [coordinateProjectionMatrix, Matrix.rank_diagonal]
  let e : {i : Fin n // (if i∈I then (1:ℝ) else 0) ≠ 0} ≃ I :=
    { toFun := fun i => ⟨i.val, by simpa using i.property⟩
      invFun := fun i => ⟨i.val, by simp [i.property]⟩
      left_inv := fun i => by rfl
      right_inv := fun i => by rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe I)

/-- The coordinate projection matrix acts as the Euclidean coordinate mask. -/
lemma coordinateProjectionMatrix_action {n : ℕ} (I : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (coordinateProjectionMatrix I) z=coordinateMask I z := by
  ext i
  change (coordinateProjectionMatrix I).mulVec (WithLp.ofLp z) i=
    if i∈I then z i else 0
  simp [coordinateProjectionMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Coordinate projection commutes with real scalar multiplication. -/
lemma coordinateMask_smul {n : ℕ} (I : Finset (Fin n)) (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    coordinateMask I (a • z)=a • coordinateMask I z := by
  ext i
  by_cases hi : i∈I <;> simp [coordinateMask,hi]

/-- A concrete coordinate block for every allowed integer target dimension. -/
def firstCoordinates (n m : ℕ) (hmn : m≤n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn)

/-- The first-coordinate block has exactly m elements. -/
lemma firstCoordinates_card (n m : ℕ) (hmn : m≤n) :
    (firstCoordinates n m hmn).card=m := by
  unfold firstCoordinates
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmn)]
  simp

end NumStability.EuclideanProjection

end

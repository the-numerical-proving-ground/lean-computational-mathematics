import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalStabilizer
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Determinant-one orthogonal block pairs and their literal matrix embedding

Pairs of orthogonal blocks with determinant product one form an actual subgroup.
The block-diagonal matrix homomorphism is injective, and its image is exactly
the coordinate-plane stabilizer. Neither block is required to have determinant
one separately. Empty coordinate blocks are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open NumStability NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
open NumStability.EuclideanProjection

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The literal product of the two block determinants. -/
def determinantProduct
    (x : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) : ℝ :=
  (x.1.val).det * (x.2.val).det

@[simp] theorem determinantProduct_one :
    determinantProduct (1 : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) = 1 := by
  simp [determinantProduct]

theorem determinantProduct_mul
    (x y : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    determinantProduct (x * y) = determinantProduct x * determinantProduct y := by
  change (x.1.val * y.1.val).det * (x.2.val * y.2.val).det =
    (x.1.val.det * x.2.val.det) * (y.1.val.det * y.2.val.det)
  rw [Matrix.det_mul, Matrix.det_mul]
  ring

/-- S(O(ι) × O(κ)), as an actual subgroup of the literal orthogonal-pair group. -/
def specialOrthogonalBlockPairs :
    Subgroup (Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) where
  carrier := {x | determinantProduct x = 1}
  one_mem' := determinantProduct_one
  mul_mem' := by
    intro x y hx hy
    change determinantProduct (x * y) = 1
    rw [determinantProduct_mul, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    have h := determinantProduct_mul x x⁻¹
    rw [mul_inv_cancel, determinantProduct_one, hx, one_mul] at h
    exact h.symm

@[simp] theorem mem_specialOrthogonalBlockPairs
    (x : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    x ∈ specialOrthogonalBlockPairs ↔ x.1.val.det * x.2.val.det = 1 := Iff.rfl

/-- The two literal coordinate blocks, valid also when one block is empty. -/
def coordinateBlockPairs (n m : ℕ) (hmn : m ≤ n) :
    Subgroup (Matrix.orthogonalGroup {i : Fin n // i ∈ firstCoordinates n m hmn} ℝ ×
      Matrix.orthogonalGroup {i : Fin n // i ∉ firstCoordinates n m hmn} ℝ) := by
  classical
  exact specialOrthogonalBlockPairs

end NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.Geometry.SpecialOrthogonal

section GenericBlocks
variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- The block-diagonal matrix whose diagonal blocks are the two orthogonal matrices of `x`. -/
def blockMatrix (x : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks x.1.val 0 0 x.2.val

lemma blockMatrix_orthogonal (x : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    blockMatrix x ∈ Matrix.orthogonalGroup (ι ⊕ κ) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
  have h₁ := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp x.1.property
  have h₂ := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp x.2.property
  simp only [blockMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    h₁, h₂, Matrix.fromBlocks_one]

lemma blockMatrix_det (x : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    (blockMatrix x).det = determinantProduct x := by
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

lemma blockMatrix_mul (x y : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ) :
    blockMatrix (x * y) = blockMatrix x * blockMatrix y := by
  change Matrix.fromBlocks (x.1.val * y.1.val) 0 0 (x.2.val * y.2.val) = _
  simp only [blockMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

lemma blockMatrix_injective : Function.Injective
    (blockMatrix : Matrix.orthogonalGroup ι ℝ × Matrix.orthogonalGroup κ ℝ → _) := by
  intro x y h
  have hb := Matrix.fromBlocks_inj.mp h
  exact Prod.ext (Subtype.ext hb.1) (Subtype.ext hb.2.2.2)

/-- Reindexing special orthogonal matrices along a bijection `e`, as a group homomorphism. -/
def reindexSO (e : (ι ⊕ κ) ≃ σ) :
    Matrix.specialOrthogonalGroup (ι ⊕ κ) ℝ →* Matrix.specialOrthogonalGroup σ ℝ where
  toFun A := ⟨Matrix.reindexAlgEquiv ℝ ℝ e A.val, by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
      have h := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
      have ht : (Matrix.reindexAlgEquiv ℝ ℝ e A.val).transpose =
          Matrix.reindexAlgEquiv ℝ ℝ e A.val.transpose := rfl
      rw [ht, ← map_mul, h, map_one]
    · rw [Matrix.det_reindexAlgEquiv]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2⟩
  map_one' := Subtype.ext (map_one (Matrix.reindexAlgEquiv ℝ ℝ e))
  map_mul' A B := Subtype.ext (map_mul (Matrix.reindexAlgEquiv ℝ ℝ e) A.val B.val)

/-- Block-diagonal embedding of `specialOrthogonalBlockPairs` in the special orthogonal group. -/
def sumBlockEmbedding :
    specialOrthogonalBlockPairs (ι := ι) (κ := κ) →*
      Matrix.specialOrthogonalGroup (ι ⊕ κ) ℝ where
  toFun x := ⟨blockMatrix x.val, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨blockMatrix_orthogonal x.val, (blockMatrix_det x.val).trans x.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.fromBlocks 1 0 0 1 = 1
    exact Matrix.fromBlocks_one
  map_mul' x y := Subtype.ext (blockMatrix_mul x.val y.val)

lemma sumBlockEmbedding_injective : Function.Injective
    (sumBlockEmbedding (ι := ι) (κ := κ)) := by
  intro x y h
  exact Subtype.ext (blockMatrix_injective (congrArg Subtype.val h))

end GenericBlocks

/-- Literal block-diagonal matrix embedding of the independently defined pair group. -/
def coordinateEmbedding (n m : ℕ) (hmn : m ≤ n) :
    coordinateBlockPairs n m hmn →* Frobenius.SpecialOrthogonal n := by
  classical
  exact (reindexSO (Equiv.sumCompl (fun i : Fin n => i ∈ firstCoordinates n m hmn))).comp
    sumBlockEmbedding

lemma coordinateEmbedding_injective (n m : ℕ) (hmn : m ≤ n) :
    Function.Injective (coordinateEmbedding n m hmn) := by
  classical
  intro x y h
  apply sumBlockEmbedding_injective
  apply Subtype.ext
  apply (Matrix.reindexAlgEquiv ℝ ℝ
    (Equiv.sumCompl (fun i : Fin n => i ∈ firstCoordinates n m hmn))).injective
  exact congrArg Subtype.val h

lemma coordinateEmbedding_val (n m : ℕ) (hmn : m ≤ n)
    (x : coordinateBlockPairs n m hmn) :
    (coordinateEmbedding n m hmn x).val =
      Matrix.reindex (Equiv.sumCompl (fun i : Fin n => i ∈ firstCoordinates n m hmn))
        (Equiv.sumCompl (fun i : Fin n => i ∈ firstCoordinates n m hmn))
        (blockMatrix x.val) := rfl

lemma coordinateEmbedding_block (n m : ℕ) (hmn : m ≤ n)
    (x : coordinateBlockPairs n m hmn) :
    BlockPreserving (firstCoordinates n m hmn) (coordinateEmbedding n m hmn x).val := by
  classical
  intro i j hij
  rw [coordinateEmbedding_val]
  by_cases hi : i ∈ firstCoordinates n m hmn <;>
    by_cases hj : j ∈ firstCoordinates n m hmn
  · exact False.elim (hij (by simp [hi,hj]))
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg, hi, hj, blockMatrix]
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg, hi, hj, blockMatrix]
  · exact False.elim (hij (by simp [hi,hj]))

/-- Extracting the two actual diagonal blocks gives a genuine determinant-one pair. -/
def pairOfStabilizer (n m : ℕ) (hmn : m ≤ n)
    (A : coordinateStabilizer n m hmn) : coordinateBlockPairs n m hmn := by
  classical
  have hb := stabilizer_two_orthogonal_blocks n m hmn A.val A.property
  refine ⟨(⟨Matrix.toBlock A.val.val (fun i => i ∈ firstCoordinates n m hmn)
      (fun i => i ∈ firstCoordinates n m hmn), hb.1⟩,
    ⟨Matrix.toBlock A.val.val (fun i => i ∉ firstCoordinates n m hmn)
      (fun i => i ∉ firstCoordinates n m hmn), hb.2.1⟩), ?_⟩
  exact hb.2.2

lemma coordinateEmbedding_pairOfStabilizer (n m : ℕ) (hmn : m ≤ n)
    (A : coordinateStabilizer n m hmn) :
    coordinateEmbedding n m hmn (pairOfStabilizer n m hmn A) = A.val := by
  classical
  apply Subtype.ext
  have hb := (mem_stabilizer_iff_block n m hmn A.val).mp A.property
  ext i j
  rw [coordinateEmbedding_val]
  by_cases hi : i ∈ firstCoordinates n m hmn <;>
    by_cases hj : j ∈ firstCoordinates n m hmn
  · simp [pairOfStabilizer, blockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.toBlock_apply, Equiv.sumCompl_symm_apply_of_pos, hi, hj]
  · have hz := hb i j (by simp [hi,hj])
    simp [pairOfStabilizer, blockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hi, hj, hz]
  · have hz := hb i j (by simp [hi,hj])
    simp [pairOfStabilizer, blockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hi, hj, hz]
  · simp [pairOfStabilizer, blockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.toBlock_apply, Equiv.sumCompl_symm_apply_of_neg, hi, hj]

/-- The image of the literal block-pair map IS the actual coordinate stabilizer. -/
theorem range_coordinateEmbedding (n m : ℕ) (hmn : m ≤ n) :
    (coordinateEmbedding n m hmn).range = coordinateStabilizer n m hmn := by
  ext A
  constructor
  · rintro ⟨x,rfl⟩
    exact (mem_stabilizer_iff_block n m hmn _).mpr (coordinateEmbedding_block n m hmn x)
  · intro hA
    exact ⟨pairOfStabilizer n m hmn ⟨A,hA⟩,
      coordinateEmbedding_pairOfStabilizer n m hmn ⟨A,hA⟩⟩

end NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks

/-- The literal block-pair map with codomain restricted to its proved stabilizer image. -/
def blockToStabilizer (n m : ℕ) (hmn : m ≤ n) :
    coordinateBlockPairs n m hmn →* coordinateStabilizer n m hmn where
  toFun x := ⟨coordinateEmbedding n m hmn x,
    (mem_stabilizer_iff_block n m hmn _).mpr (coordinateEmbedding_block n m hmn x)⟩
  map_one' := Subtype.ext (map_one (coordinateEmbedding n m hmn))
  map_mul' x y := Subtype.ext (map_mul (coordinateEmbedding n m hmn) x y)

lemma blockToStabilizer_bijective (n m : ℕ) (hmn : m ≤ n) :
    Function.Bijective (blockToStabilizer n m hmn) := by
  constructor
  · intro x y h
    exact coordinateEmbedding_injective n m hmn (congrArg Subtype.val h)
  · intro A
    exact ⟨pairOfStabilizer n m hmn A,
      Subtype.ext (coordinateEmbedding_pairOfStabilizer n m hmn A)⟩

/-- S(O(I)×O(Iᶜ)) is genuinely isomorphic to the actual coordinate stabilizer. -/
def blockPairsEquivStabilizer (n m : ℕ) (hmn : m ≤ n) :
    coordinateBlockPairs n m hmn ≃* coordinateStabilizer n m hmn :=
  MulEquiv.ofBijective (blockToStabilizer n m hmn) (blockToStabilizer_bijective n m hmn)

@[simp] theorem blockPairsEquivStabilizer_val (n m : ℕ) (hmn : m ≤ n)
    (x : coordinateBlockPairs n m hmn) :
    (blockPairsEquivStabilizer n m hmn x).val = coordinateEmbedding n m hmn x := rfl

/-- The subgroup fiber condition is proved from the literal block embedding. -/
theorem orbit_fiber_iff_block_image (n m : ℕ) (hmn : m ≤ n)
    (A B : Frobenius.SpecialOrthogonal n) :
    act n m A (reference n m hmn) = act n m B (reference n m hmn) ↔
      A⁻¹ * B ∈ (coordinateEmbedding n m hmn).range := by
  rw [range_coordinateEmbedding]
  exact orbit_fiber_iff n m hmn A B

/-- The rank-zero image is the entire actual SO(n), including n=1. -/
theorem block_image_zero (n : ℕ) :
    (coordinateEmbedding n 0 (Nat.zero_le n)).range = ⊤ := by
  rw [range_coordinateEmbedding, zero_rank_stabilizer_eq_top]

/-- The full-rank image is also the entire actual SO(n). -/
theorem block_image_full (n : ℕ) :
    (coordinateEmbedding n n (le_refl n)).range = ⊤ := by
  rw [range_coordinateEmbedding, full_rank_stabilizer_eq_top]


end NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
end

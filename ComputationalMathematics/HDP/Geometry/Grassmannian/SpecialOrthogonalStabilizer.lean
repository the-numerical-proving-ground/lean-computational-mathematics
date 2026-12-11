import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbit
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Coordinate stabilizers in the special orthogonal action

The actual coordinate stabilizer is characterized by projector commutation and
orthogonal coordinate blocks with determinant product one. Ordinary subgroup
cosets identify the actual unoriented Grassmannian in every positive dimension,
including the zero-rank and full-rank endpoints.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open NumStability NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer

private instance soGrassAction (n m : ℕ) :
    MulAction (Frobenius.SpecialOrthogonal n) (Grassmannian n m) where
  smul := act n m
  one_smul := act_one n m
  mul_smul := act_mul n m

/-- The actual coordinate-plane stabilizer, with no incorrect connected-block
replacement. -/
def coordinateStabilizer (n m : ℕ) (hmn : m ≤ n) :
    Subgroup (Frobenius.SpecialOrthogonal n) :=
  MulAction.stabilizer (Frobenius.SpecialOrthogonal n) (reference n m hmn)

@[simp] theorem mem_coordinateStabilizer (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    A ∈ coordinateStabilizer n m hmn ↔ act n m A (reference n m hmn) =
      reference n m hmn := Iff.rfl

/-- Equal orbit values are exactly the actual stabilizer coset relation. -/
theorem orbit_fiber_iff (n m : ℕ) (hmn : m ≤ n)
    (A B : Frobenius.SpecialOrthogonal n) :
    act n m A (reference n m hmn) = act n m B (reference n m hmn) ↔
      A⁻¹ * B ∈ coordinateStabilizer n m hmn := by
  constructor
  · intro h
    change act n m (A⁻¹ * B) (reference n m hmn) = reference n m hmn
    rw [act_mul, ← h, ← act_mul, inv_mul_cancel, act_one]
  · intro h
    have hf : act n m (A⁻¹ * B) (reference n m hmn) = reference n m hmn := h
    have hc := congrArg (act n m A) hf
    rw [← act_mul, mul_inv_cancel_left] at hc
    exact hc.symm

/-- These are cosets of a subgroup, not a quotient-group structure. -/
theorem orbit_fiber_iff_coset_eq (n m : ℕ) (hmn : m ≤ n)
    (A B : Frobenius.SpecialOrthogonal n) :
    act n m A (reference n m hmn) = act n m B (reference n m hmn) ↔
      (QuotientGroup.mk A : Frobenius.SpecialOrthogonal n ⧸
        coordinateStabilizer n m hmn) = QuotientGroup.mk B := by
  rw [QuotientGroup.eq]
  exact orbit_fiber_iff n m hmn A B

/-- Existing SO transitivity makes the actual orbit the whole carrier. -/
def orbitEquivGrassmannian (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    MulAction.orbit (Frobenius.SpecialOrthogonal n) (reference n m hmn) ≃
      Grassmannian n m where
  toFun := Subtype.val
  invFun E := ⟨E, by
    obtain ⟨A, hA⟩ := reference_orbit_surjective n m hn hmn E
    exact ⟨A, hA⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The ordinary orbit-stabilizer equivalence on the actual unoriented space. -/
def quotientEquivGrassmannian (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (Frobenius.SpecialOrthogonal n ⧸ coordinateStabilizer n m hmn) ≃
      Grassmannian n m :=
  (MulAction.orbitEquivQuotientStabilizer
    (Frobenius.SpecialOrthogonal n) (reference n m hmn)).symm.trans
      (orbitEquivGrassmannian n m hn hmn)

@[simp] theorem quotientEquivGrassmannian_mk (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    quotientEquivGrassmannian n m hn hmn (QuotientGroup.mk A) =
      act n m A (reference n m hmn) := by
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply
    (Frobenius.SpecialOrthogonal n) (reference n m hmn) A

/-- No orientation character is present at the zero-rank endpoint. -/
theorem zero_rank_stabilizer_eq_top (n : ℕ) :
    coordinateStabilizer n 0 (Nat.zero_le n) = ⊤ := by
  ext A
  change (act n 0 A (reference n 0 (Nat.zero_le n)) =
    reference n 0 (Nat.zero_le n)) ↔ True
  have hr := zero_rank_endpoint n (1 : Frobenius.SpecialOrthogonal n)
  rw [act_one] at hr
  exact ⟨fun _ => trivial, fun _ => (zero_rank_endpoint n A).trans hr.symm⟩

/-- The full-rank endpoint also has the entire SO group as stabilizer. -/
theorem full_rank_stabilizer_eq_top (n : ℕ) :
    coordinateStabilizer n n (le_refl n) = ⊤ := by
  ext A
  change (act n n A (reference n n (le_refl n)) =
    reference n n (le_refl n)) ↔ True
  have hr := full_rank_endpoint n (1 : Frobenius.SpecialOrthogonal n)
  rw [act_one] at hr
  exact ⟨fun _ => trivial, fun _ => (full_rank_endpoint n A).trans hr.symm⟩

/-- Orthogonality and the actual inverse-rotation projector identity identify
the actual stabilizer with commutation by the coordinate projector. -/
theorem mem_stabilizer_iff_commute_projection (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    A ∈ coordinateStabilizer n m hmn ↔
      coordinateProjectionMatrix (firstCoordinates n m hmn) * A.val =
        A.val * coordinateProjectionMatrix (firstCoordinates n m hmn) := by
  let P := coordinateProjectionMatrix (firstCoordinates n m hmn)
  have horth : A.val * A.val.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have hleft : A.val.transpose * A.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have hproj : subspaceProjectionMatrix n
      (act n m A⁻¹ (reference n m hmn)).val = A.val.transpose * P * A.val := by
    change subspaceProjectionMatrix n
      (rotateSubspace n (toO n A⁻¹) (reference n m hmn).val) = _
    have h := projectionMatrix_forwardInverseRotation n (toO n A)
      (reference n m hmn).val
    rw [reference_projection] at h
    exact h
  have hinv : A ∈ coordinateStabilizer n m hmn ↔
      A⁻¹ ∈ coordinateStabilizer n m hmn :=
    (coordinateStabilizer n m hmn).inv_mem_iff.symm
  rw [hinv, mem_coordinateStabilizer]
  have hm : act n m A⁻¹ (reference n m hmn) = reference n m hmn ↔
      A.val.transpose * P * A.val = P := by
    constructor
    · intro h
      have hp := congrArg (fun E : Grassmannian n m =>
        subspaceProjectionMatrix n E.val) h
      rw [hproj, reference_projection] at hp
      exact hp
    · intro h
      apply Subtype.ext
      apply subspaceProjectionMatrix_injective n
      rw [hproj, reference_projection]
      exact h
  rw [hm]
  constructor
  · intro h
    have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => A.val * M) h
    simpa only [← Matrix.mul_assoc, horth, Matrix.one_mul] using hc
  · intro h
    calc
      A.val.transpose * P * A.val = A.val.transpose * (P * A.val) := by
        rw [Matrix.mul_assoc]
      _ = A.val.transpose * (A.val * P) := congrArg (fun M => A.val.transpose * M) h
      _ = P := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- Off-diagonal blocks vanish. This predicate imposes no separate block
determinant-one requirement. -/
def BlockPreserving {n : ℕ} (I : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ¬(i ∈ I ↔ j ∈ I) → M i j = 0

theorem commute_coordinateProjection_iff_block {n : ℕ} (I : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    coordinateProjectionMatrix I * M = M * coordinateProjectionMatrix I ↔
      BlockPreserving I M := by
  classical
  constructor
  · intro h i j hij
    have he := congrFun (congrFun h i) j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · exact False.elim (hij (by simp [hi, hj]))
    · simpa [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
        using he
    · have hz : (0 : ℝ) = M i j := by
        simpa [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
          using he
      exact hz.symm
    · exact False.elim (hij (by simp [hi, hj]))
  · intro h
    ext i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
    · have hz := h i j (by simp [hi, hj])
      simp [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hz]
    · have hz := h i j (by simp [hi, hj])
      simp [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hz]
    · simp [coordinateProjectionMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

/-- First exact characterization: the true stabilizer is the block-preserving
part of the determinant-one orthogonal group. -/
theorem mem_stabilizer_iff_block (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    A ∈ coordinateStabilizer n m hmn ↔
      BlockPreserving (firstCoordinates n m hmn) A.val := by
  rw [mem_stabilizer_iff_commute_projection, commute_coordinateProjection_iff_block]

/-- Each diagonal block of a block-preserving orthogonal matrix is orthogonal. -/
theorem diagonal_block_orthogonal {n : ℕ} (I : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : BlockPreserving I M) :
    Matrix.toBlock M (fun i => i ∈ I) (fun i => i ∈ I) ∈
      Matrix.orthogonalGroup {i : Fin n // i ∈ I} ℝ := by
  classical
  apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ =>
    Matrix.toBlock B (fun i => i ∈ I) (fun i => i ∈ I))
      ((Matrix.mem_orthogonalGroup_iff _ ℝ).mp hM)
  have hz : Matrix.toBlock M (fun i => i ∈ I) (fun i => ¬i ∈ I) = 0 := by
    ext i j
    exact hB i.val j.val (by simp [i.property, j.property])
  have ht : Matrix.toBlock M.transpose (fun i => i ∈ I) (fun i => i ∈ I) =
      (Matrix.toBlock M (fun i => i ∈ I) (fun i => i ∈ I)).transpose := rfl
  rw [Matrix.toBlock_mul_eq_add (fun i => i ∈ I) (fun i => i ∈ I)
    (fun i => i ∈ I), hz, Matrix.zero_mul, add_zero, ht, Matrix.toBlock_one_self] at h
  have hfin : Subtype.fintype (fun i : Fin n => i ∈ I) =
      Finset.Subtype.fintype I := Subsingleton.elim _ _
  rw [hfin] at h
  exact h

/-- The product of the TWO block determinants is one; individual block signs
are not forced positive. This is the S(O×O) constraint. -/
theorem stabilizer_block_det_product (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) (hA : A ∈ coordinateStabilizer n m hmn) :
    (Matrix.toSquareBlockProp A.val (fun i => i ∈ firstCoordinates n m hmn)).det *
      (Matrix.toSquareBlockProp A.val (fun i => ¬i ∈ firstCoordinates n m hmn)).det = 1 := by
  classical
  have hb := (mem_stabilizer_iff_block n m hmn A).mp hA
  have hd := Matrix.twoBlockTriangular_det A.val
    (fun i => i ∈ firstCoordinates n m hmn) (fun i hi j hj =>
      hb i j (by simp [hi, hj]))
  have hfin : Subtype.fintype (fun i : Fin n => i ∈ firstCoordinates n m hmn) =
      Finset.Subtype.fintype (firstCoordinates n m hmn) := Subsingleton.elim _ _
  rw [hfin] at hd
  exact hd.symm.trans (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2

/-- Both genuine orthogonal blocks and their total determinant constraint. -/
theorem stabilizer_two_orthogonal_blocks (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) (hA : A ∈ coordinateStabilizer n m hmn) :
    let I := firstCoordinates n m hmn
    (Matrix.toBlock A.val (fun i => i ∈ I) (fun i => i ∈ I) ∈
        Matrix.orthogonalGroup {i : Fin n // i ∈ I} ℝ) ∧
      (Matrix.toBlock A.val (fun i => ¬i ∈ I) (fun i => ¬i ∈ I) ∈
        Matrix.orthogonalGroup {i : Fin n // ¬i ∈ I} ℝ) ∧
      (Matrix.toSquareBlockProp A.val (fun i => i ∈ I)).det *
        (Matrix.toSquareBlockProp A.val (fun i => ¬i ∈ I)).det = 1 := by
  classical
  let I := firstCoordinates n m hmn
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have hb := (mem_stabilizer_iff_block n m hmn A).mp hA
  change BlockPreserving I A.val at hb
  have hc : Matrix.toBlock A.val (fun i => ¬i ∈ I) (fun i => ¬i ∈ I) ∈
      Matrix.orthogonalGroup {i : Fin n // ¬i ∈ I} ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ =>
      Matrix.toBlock B (fun i => ¬i ∈ I) (fun i => ¬i ∈ I))
        ((Matrix.mem_orthogonalGroup_iff _ ℝ).mp horth)
    have hz : Matrix.toBlock A.val (fun i => ¬i ∈ I) (fun i => i ∈ I) = 0 := by
      ext i j
      exact hb i.val j.val (fun hij => i.property (hij.mpr j.property))
    have ht : Matrix.toBlock A.val.transpose (fun i => ¬i ∈ I) (fun i => ¬i ∈ I) =
        (Matrix.toBlock A.val (fun i => ¬i ∈ I) (fun i => ¬i ∈ I)).transpose := rfl
    rw [Matrix.toBlock_mul_eq_add (fun i => ¬i ∈ I) (fun i => i ∈ I)
      (fun i => ¬i ∈ I)] at h
    have hfin : Subtype.fintype (fun i : Fin n => i ∈ I) =
        Finset.Subtype.fintype I := Subsingleton.elim _ _
    rw [hfin] at h
    rw [hz, Matrix.zero_mul, zero_add, ht, Matrix.toBlock_one_self] at h
    exact h
  exact ⟨diagonal_block_orthogonal I A.val horth hb, hc,
    stabilizer_block_det_product n m hmn A hA⟩

/-- The two actual coordinate index types have exactly the intended sizes,
including an empty block at either endpoint. -/
theorem coordinate_block_cardinals (n m : ℕ) (hmn : m ≤ n) :
    Fintype.card {i : Fin n // i ∈ firstCoordinates n m hmn} = m ∧
      Fintype.card {i : Fin n // ¬i ∈ firstCoordinates n m hmn} = n - m := by
  classical
  have hc : Fintype.card {i : Fin n // i ∈ firstCoordinates n m hmn} = m := by
    change Fintype.card (firstCoordinates n m hmn) = m
    rw [Fintype.card_coe, firstCoordinates_card]
  refine ⟨hc, ?_⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, hc]

/-- Complete membership criterion on the ACTUAL SO carrier: two orthogonal
blocks, zero off-block entries, and total block determinant one. -/
theorem mem_stabilizer_iff_special_orthogonal_blocks (n m : ℕ) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    A ∈ coordinateStabilizer n m hmn ↔
      let I := firstCoordinates n m hmn
      BlockPreserving I A.val ∧
        (Matrix.toBlock A.val (fun i => i ∈ I) (fun i => i ∈ I) ∈
          Matrix.orthogonalGroup {i : Fin n // i ∈ I} ℝ) ∧
        (Matrix.toBlock A.val (fun i => ¬i ∈ I) (fun i => ¬i ∈ I) ∈
          Matrix.orthogonalGroup {i : Fin n // ¬i ∈ I} ℝ) ∧
        (Matrix.toSquareBlockProp A.val (fun i => i ∈ I)).det *
          (Matrix.toSquareBlockProp A.val (fun i => ¬i ∈ I)).det = 1 := by
  constructor
  · intro hA
    exact ⟨(mem_stabilizer_iff_block n m hmn A).mp hA,
      stabilizer_two_orthogonal_blocks n m hmn A hA⟩
  · intro hA
    exact (mem_stabilizer_iff_block n m hmn A).mpr hA.1

end NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer

end

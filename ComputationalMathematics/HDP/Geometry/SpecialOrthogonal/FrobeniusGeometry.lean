import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusDefs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Frobenius topology and compactness of special orthogonal groups

Entry coordinates identify the named Frobenius metric topology with the usual
matrix-subspace topology. The determinant-one orthogonal matrices form a closed
subset of the compact box of matrices whose entries lie in [-1, 1]. These
results include dimension zero and require no choice of probability law.
-/

noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- Unnormalized matrix-entry coordinates as a Euclidean homeomorphism. -/
def ambientHomeomorph (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₜ MatrixCoordinates n :=
  Homeomorph.piCurry.symm.trans (PiLp.homeomorph 2 (fun _ : Fin n × Fin n => ℝ)).symm

/-- Flattening the entries embeds the group in its ambient Euclidean matrix space. -/
theorem entries_isEmbedding (n : ℕ) : Topology.IsEmbedding (entries n) := by
  exact (ambientHomeomorph n).isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- The Frobenius metric induces exactly the usual matrix-subspace topology. -/
theorem frobeniusTopology_eq (n : ℕ) :
    frobeniusTopology n = (inferInstance : TopologicalSpace (SpecialOrthogonal n)) := by
  exact (entries_isEmbedding n).eq_induced.symm

/-- The induced distance is the unnormalized Frobenius chord distance. -/
theorem frobeniusDistance_eq (n : ℕ) (A B : SpecialOrthogonal n) :
    frobeniusDistance n A B =
      Real.sqrt (∑ ij : Fin n × Fin n, (A.val ij.1 ij.2 - B.val ij.1 ij.2) ^ 2) := by
  change dist (entries n A) (entries n B) = _
  rw [EuclideanSpace.dist_eq]
  simp only [entries, PiLp.toLp_apply, Real.dist_eq, sq_abs]

/-- Inversion in the real special orthogonal group is matrix transpose. -/
theorem inverse_val (n : ℕ) (A : SpecialOrthogonal n) :
    (A⁻¹ : SpecialOrthogonal n).val = A.val.transpose := by
  rfl

/-- The determinant-one orthogonal matrices form a closed set. -/
theorem specialOrthogonal_isClosed (n : ℕ) :
    IsClosed (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hset : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {A | A.transpose * A = 1} ∩ {A | A.det = 1} := by
    ext A
    exact Matrix.mem_specialOrthogonalGroup_iff.trans
      (and_congr_left fun _ => Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ)
  rw [hset]
  exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

/-- Every entry of a real orthogonal matrix lies between minus one and one. -/
theorem specialOrthogonal_entry_bounds (n : ℕ) (A : SpecialOrthogonal n) (i j : Fin n) :
    -1 ≤ A.val i j ∧ A.val i j ≤ 1 := by
  have h := ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.prop).1)
  have hj := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hj
  have hs : (A.val i j) ^ 2 ≤ ∑ k : Fin n, (A.val k j) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A.val k j)) (Finset.mem_univ i)
  simp only [pow_two] at hs
  rw [hj] at hs
  constructor <;> nlinarith [sq_nonneg (A.val i j + 1), sq_nonneg (A.val i j - 1)]

/-- The determinant-one orthogonal matrices form a compact set. -/
theorem specialOrthogonal_isCompact (n : ℕ) :
    IsCompact (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).matrix.of_isClosed_subset
    (specialOrthogonal_isClosed n)
  intro A hA
  change ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1
  exact specialOrthogonal_entry_bounds n ⟨A, hA⟩

/-- Compactness of the actual special orthogonal group in every finite dimension. -/
theorem specialOrthogonal_compactSpace (n : ℕ) : CompactSpace (SpecialOrthogonal n) :=
  isCompact_iff_compactSpace.mp (specialOrthogonal_isCompact n)

instance instIsTopologicalGroup (n : ℕ) : IsTopologicalGroup (SpecialOrthogonal n) where
  toContinuousMul := inferInstance
  continuous_inv := by
    apply continuous_induced_rng.mpr
    change Continuous (fun A : SpecialOrthogonal n => A.val.transpose)
    exact continuous_subtype_val.matrix_transpose

instance instCompactSpace (n : ℕ) : CompactSpace (SpecialOrthogonal n) :=
  specialOrthogonal_compactSpace n


/-- The named Frobenius Borel sigma-algebra is the usual Borel sigma-algebra. -/
theorem frobeniusBorel_eq (n : ℕ) : frobeniusBorel n = borel (SpecialOrthogonal n) := by
  unfold frobeniusBorel
  rw [frobeniusTopology_eq]

end NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

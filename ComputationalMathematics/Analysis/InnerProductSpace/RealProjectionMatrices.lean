import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateProjection
import ComputationalMathematics.Analysis.TestMatrices.Gaussian.GaussianOrthogonal
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalHaar
import ComputationalMathematics.Analysis.SingularValues.Isometries
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-!
# Real orthogonal projection matrices

Deterministic orthogonal conjugation, rank/spectral representation, actual subspace projection matrices, trace=rank and measurable projection rank stratum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace NumStability.RealProjection
open NumStability.EuclideanProjection

/-- Haar-rotating a fixed coordinate subspace gives this genuine conjugated
orthogonal projection, with the same deterministic rank. -/
def conjugatedCoordinateProjectionMatrix {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ).transpose * coordinateProjectionMatrix I * U

/-- An orthogonal matrix times its transpose is the identity. -/
private lemma orthogonal_mul_transpose {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) *
      (U : Matrix (Fin n) (Fin n) ℝ).transpose=1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.property

/-- The transpose of an orthogonal matrix times that matrix is the identity. -/
private lemma orthogonal_transpose_mul {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ).transpose *
      (U : Matrix (Fin n) (Fin n) ℝ)=1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using U.property.1

/-- An orthogonally conjugated coordinate projection is symmetric. -/
lemma conjugatedCoordinateProjectionMatrix_transpose {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (conjugatedCoordinateProjectionMatrix I U).transpose=conjugatedCoordinateProjectionMatrix I U := by
  simp [conjugatedCoordinateProjectionMatrix, Matrix.transpose_mul, coordinateProjectionMatrix_transpose,
    Matrix.mul_assoc]

/-- An orthogonally conjugated coordinate projection is idempotent. -/
lemma conjugatedCoordinateProjectionMatrix_sq {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    conjugatedCoordinateProjectionMatrix I U * conjugatedCoordinateProjectionMatrix I U=conjugatedCoordinateProjectionMatrix I U := by
  calc
    _ = (U : Matrix (Fin n) (Fin n) ℝ).transpose * coordinateProjectionMatrix I *
        ((U : Matrix (Fin n) (Fin n) ℝ) *
          (U : Matrix (Fin n) (Fin n) ℝ).transpose) * coordinateProjectionMatrix I * U := by
      dsimp [conjugatedCoordinateProjectionMatrix]
      noncomm_ring
    _ = _ := by
      rw [orthogonal_mul_transpose]
      simpa only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, conjugatedCoordinateProjectionMatrix] using
        congrArg (fun D : Matrix (Fin n) (Fin n) ℝ =>
          (U : Matrix (Fin n) (Fin n) ℝ).transpose * D * U) (coordinateProjectionMatrix_sq I)

/-- Undoing the orthogonal conjugation recovers the coordinate projection. -/
lemma conjugate_coordinateProjectionMatrix {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * conjugatedCoordinateProjectionMatrix I U *
      (U : Matrix (Fin n) (Fin n) ℝ).transpose = coordinateProjectionMatrix I := by
  dsimp [conjugatedCoordinateProjectionMatrix]
  calc
    _ = ((U : Matrix (Fin n) (Fin n) ℝ) *
        (U : Matrix (Fin n) (Fin n) ℝ).transpose) * coordinateProjectionMatrix I *
        ((U : Matrix (Fin n) (Fin n) ℝ) *
          (U : Matrix (Fin n) (Fin n) ℝ).transpose) := by noncomm_ring
    _ = _ := by simp only [orthogonal_mul_transpose, Matrix.one_mul, Matrix.mul_one]

/-- Orthogonal conjugation preserves the coordinate projection rank. -/
lemma conjugatedCoordinateProjectionMatrix_rank {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (conjugatedCoordinateProjectionMatrix I U).rank=I.card := by
  have hp : (conjugatedCoordinateProjectionMatrix I U).rank ≤ (coordinateProjectionMatrix I).rank := by
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hd : (coordinateProjectionMatrix I).rank ≤ (conjugatedCoordinateProjectionMatrix I U).rank := by
    rw [← conjugate_coordinateProjectionMatrix I U]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact (le_antisymm hp hd).trans (coordinateProjectionMatrix_rank I)

/-- Every sampled matrix is an actual orthogonal projection: its Euclidean
linear map is idempotent and its image is orthogonal to its kernel. -/
lemma conjugatedCoordinateProjectionMatrix_isOrthogonalProjection {n : ℕ} (I : Finset (Fin n))
    (U : Matrix.orthogonalGroup (Fin n) ℝ) : IsRealOrthogonalProjectionMatrix (conjugatedCoordinateProjectionMatrix I U) := by
  have hPid : IsIdempotentElem (Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U)) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp,
      ← Matrix.toLpLin_mul_same, conjugatedCoordinateProjectionMatrix_sq]
  have hPHerm : (conjugatedCoordinateProjectionMatrix I U).IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      conjugatedCoordinateProjectionMatrix_transpose I U
  have hPsymm : (Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hPHerm
  exact ⟨hPid,(LinearMap.IsIdempotentElem.isSymmetric_iff_isOrtho_range_ker hPid).mp hPsymm⟩

/-- Right translation of Haar matrices conjugates the actual projections. -/
lemma conjugatedCoordinateProjectionMatrix_mul {n : ℕ} (I : Finset (Fin n))
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    conjugatedCoordinateProjectionMatrix I (U*V) =
      (V : Matrix (Fin n) (Fin n) ℝ).transpose * conjugatedCoordinateProjectionMatrix I U * V := by
  change ((U : Matrix (Fin n) (Fin n) ℝ) * V).transpose * coordinateProjectionMatrix I *
      ((U : Matrix (Fin n) (Fin n) ℝ) * V) = _
  rw [Matrix.transpose_mul]
  dsimp [conjugatedCoordinateProjectionMatrix]
  noncomm_ring

/-- The conjugated projection matrix depends continuously on the orthogonal parameter. -/
lemma continuous_conjugatedCoordinateProjectionMatrix {n : ℕ} (I : Finset (Fin n)) :
    Continuous (conjugatedCoordinateProjectionMatrix I) := by
  unfold conjugatedCoordinateProjectionMatrix
  fun_prop

/-- The final orthogonal rotation in an actual conjugated projection preserves
norm, leaving precisely the coordinate-block norm of the Haar-rotated vector. -/
lemma conjugatedCoordinateProjectionMatrix_action_norm {n : ℕ} (I : Finset (Fin n))
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖=
      ‖coordinateMask I (orthogonalGroupEuclideanLinearIsometryEquiv n U z)‖ := by
  have hnorm (w : EuclideanSpace ℝ (Fin n)) :
      ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ).transpose w‖=‖w‖ := by
    change ‖orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹ w‖=‖w‖
    exact (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).norm_map w
  rw [conjugatedCoordinateProjectionMatrix, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, hnorm, coordinateProjectionMatrix_action]
  rfl

/-- Canonical orthogonal projections contract the actual Euclidean norm. -/
lemma conjugatedCoordinateProjectionMatrix_norm_le {n : ℕ} (I : Finset (Fin n))
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖≤‖z‖ := by
  rw [conjugatedCoordinateProjectionMatrix_action_norm]
  exact (coordinateMask_norm_le I _).trans_eq
    ((orthogonalGroupEuclideanLinearIsometryEquiv n U).norm_map z)

/-- The norm of a conjugated projection applied to a fixed vector is continuous. -/
lemma continuous_haarProjection_norm {n : ℕ} (I : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ=>‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖) := by
  change Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ=>
    ‖WithLp.toLp 2 ((conjugatedCoordinateProjectionMatrix I U).mulVec (WithLp.ofLp z))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n=>ℝ)).comp
    ((continuous_conjugatedCoordinateProjectionMatrix I).matrix_mulVec continuous_const)).norm

/-- Every symmetric idempotent matrix has an actual orthogonal coordinate
projection representation. Its coordinate-block size is exactly its rank. -/
theorem exists_coordinate_projection_representation {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hSym : P.transpose=P) (hIdem : P*P=P) :
    ∃ I : Finset (Fin n), ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      P=conjugatedCoordinateProjectionMatrix I U ∧ I.card=P.rank := by
  classical
  have hP : P.IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hSym
  let V : Matrix.orthogonalGroup (Fin n) ℝ := hP.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star V)
  have heP : e P=Matrix.diagonal hP.eigenvalues := by
    simpa [e,V,Unitary.conjStarAlgAut_star_apply] using hP.conjStarAlgAut_star_eigenvectorUnitary
  have hDiagSq : Matrix.diagonal hP.eigenvalues * Matrix.diagonal hP.eigenvalues=
      Matrix.diagonal hP.eigenvalues := by
    calc
      _ = e (P*P) := by rw [map_mul,heP]
      _ = _ := by rw [hIdem,heP]
  have hEigen (i : Fin n) : hP.eigenvalues i=0 ∨ hP.eigenvalues i=1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ=>M i i) hDiagSq
    simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] at h
    have hprod : hP.eigenvalues i*(hP.eigenvalues i-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hzero|hone
    · exact Or.inl hzero
    · right
      linarith
  let I := Finset.univ.filter (fun i=>hP.eigenvalues i=1)
  have hDiag : Matrix.diagonal hP.eigenvalues=coordinateProjectionMatrix I := by
    ext i j
    by_cases hij : i=j
    · subst j
      rcases hEigen i with hzero|hone
      · simp [coordinateProjectionMatrix,I,hzero]
      · simp [coordinateProjectionMatrix,I,hone]
    · simp [coordinateProjectionMatrix,Matrix.diagonal,hij]
  have hRep : P=conjugatedCoordinateProjectionMatrix I (star V) := by
    have h := hP.spectral_theorem
    simp only [RCLike.ofReal_real_eq_id,Function.id_comp] at h
    rw [hDiag] at h
    simpa [conjugatedCoordinateProjectionMatrix,V,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨I,star V,hRep,?_⟩
  rw [hRep,conjugatedCoordinateProjectionMatrix_rank]

/-- The outer orthogonal factor preserves the projected Euclidean norm. -/
lemma orthogonal_conjugation_norm_action (d : ℕ) (U : Matrix.orthogonalGroup (Fin (d+1)) ℝ)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (z : EuclideanSpace ℝ (Fin (d+1))) :
    ‖Matrix.toEuclideanLin ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) z‖=
      ‖Matrix.toEuclideanLin M (orthogonalGroupEuclideanLinearIsometryEquiv (d+1) U z)‖ := by
  have hnorm (w : EuclideanSpace ℝ (Fin (d+1))) :
      ‖Matrix.toEuclideanLin (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose w‖=‖w‖ := by
    change ‖orthogonalGroupEuclideanLinearIsometryEquiv (d+1) U⁻¹ w‖=‖w‖
    exact (orthogonalGroupEuclideanLinearIsometryEquiv (d+1) U⁻¹).norm_map w
  rw [Matrix.toLpLin_mul_same,LinearMap.comp_apply,Matrix.toLpLin_mul_same,LinearMap.comp_apply,hnorm]
  rfl

/-- The matrix of the actual ambient orthogonal projection onto a real subspace.
This definition uses the genuine `Submodule.starProjection`, not a chosen basis. -/
def subspaceProjectionMatrix (n : ℕ) (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm E.starProjection.toLinearMap

/-- The projection matrix represents the actual ambient orthogonal projection. -/
@[simp] lemma subspaceProjectionMatrix_toLin (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.toEuclideanLin (subspaceProjectionMatrix n E)=E.starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- The projection matrix acts as the actual subspace orthogonal projection. -/
@[simp, nolint simpNF] lemma subspaceProjectionMatrix_action (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (subspaceProjectionMatrix n E) z=E.starProjection z := by
  rw [subspaceProjectionMatrix_toLin]
  rfl

/-- The actual subspace projection matrix is symmetric. -/
lemma subspaceProjectionMatrix_transpose (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceProjectionMatrix n E).transpose=subspaceProjectionMatrix n E := by
  have h : (subspaceProjectionMatrix n E).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp (by
      rw [subspaceProjectionMatrix_toLin]
      exact E.starProjection_isSymmetric)
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The actual subspace projection matrix is idempotent. -/
lemma subspaceProjectionMatrix_idempotent (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjectionMatrix n E*subspaceProjectionMatrix n E=subspaceProjectionMatrix n E := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same,subspaceProjectionMatrix_toLin]
  apply LinearMap.ext
  intro z
  exact E.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem z)

/-- The projection matrix rank is the dimension of its actual subspace. -/
lemma subspaceProjectionMatrix_rank (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceProjectionMatrix n E).rank=Module.finrank ℝ E := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  change Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (subspaceProjectionMatrix n E)))=_
  rw [subspaceProjectionMatrix_toLin,Submodule.range_starProjection]

/-- Rotating the actual subspace rotates its actual orthogonal projection by
conjugation. This supplies the algebraic bridge from an invariant subspace law
to an invariant matrix law. -/
lemma subspaceProjectionMatrix_rotation (n : ℕ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    subspaceProjectionMatrix n
      (E.map (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).toLinearEquiv.toLinearMap)=
      (U : Matrix (Fin n) (Fin n) ℝ).transpose*subspaceProjectionMatrix n E*U := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  rw [Matrix.toLpLin_mul_same,LinearMap.comp_apply,Matrix.toLpLin_mul_same,LinearMap.comp_apply,
    subspaceProjectionMatrix_action,subspaceProjectionMatrix_action]
  have h := Submodule.starProjection_map_apply
    (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹) E z
  change (E.map (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).toLinearEquiv.toLinearMap).starProjection z=
    orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹
      (E.starProjection (orthogonalGroupEuclideanLinearIsometryEquiv n U z))
  have hInverse (x : EuclideanSpace ℝ (Fin n)) :
      (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).symm x=
        orthogonalGroupEuclideanLinearIsometryEquiv n U x := by
    apply (orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).injective
    rw [(orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).apply_symm_apply]
    change x=Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ).transpose
      (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x)
    rw [←LinearMap.comp_apply,←Matrix.toLpLin_mul_same]
    have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose*
        (U : Matrix (Fin n) (Fin n) ℝ)=1 := by
      simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.UnitaryGroup.star_mul_self U
    rw [hU,Matrix.toLpLin_one,LinearMap.id_apply]
  rw [←hInverse z]
  exact h

/-- The trace of a conjugated coordinate projection is its coordinate-block size. -/
lemma conjugatedCoordinateProjectionMatrix_trace {n : ℕ} (I : Finset (Fin n)) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.trace (conjugatedCoordinateProjectionMatrix I U)=(I.card:ℝ) := by
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ)*
      (U : Matrix (Fin n) (Fin n) ℝ).transpose=1 := by
    exact orthogonal_mul_transpose U
  rw [conjugatedCoordinateProjectionMatrix,Matrix.trace_mul_cycle,hUU,Matrix.one_mul]
  simp [coordinateProjectionMatrix]

/-- The ordinary trace of a symmetric idempotent matrix equals its rank. -/
lemma symmetric_idempotent_trace_eq_rank {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hSym : P.transpose=P) (hIdem : P*P=P) : Matrix.trace P=(P.rank:ℝ) := by
  obtain ⟨I,U,hRep,hCard⟩ := exists_coordinate_projection_representation P hSym hIdem
  calc
    Matrix.trace P=(I.card:ℝ) := by rw [hRep,conjugatedCoordinateProjectionMatrix_trace]
    _ = (P.rank:ℝ) := by exact_mod_cast hCard

/-- Within actual orthogonal projections, the rank-m stratum is measurable:
it is the closed symmetric/idempotent locus with trace equal to m. -/
lemma measurableSet_rank_projection (n m : ℕ) :
    MeasurableSet {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P ∧ P*P=P ∧ P.rank=m} := by
  have hSym : MeasurableSet {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P} :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).measurableSet
  have hId : MeasurableSet {P : Matrix (Fin n) (Fin n) ℝ | P*P=P} :=
    (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).measurableSet
  have hTraceCont : Continuous (fun P : Matrix (Fin n) (Fin n) ℝ=>Matrix.trace P) := by
    change Continuous (fun P : Matrix (Fin n) (Fin n) ℝ=>∑ i,P i i)
    fun_prop
  have hTrace : MeasurableSet {P : Matrix (Fin n) (Fin n) ℝ | Matrix.trace P=(m:ℝ)} :=
    (isClosed_eq hTraceCont continuous_const).measurableSet
  have hEq : {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P ∧ P*P=P ∧ P.rank=m}=
      {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P ∧ P*P=P ∧ Matrix.trace P=(m:ℝ)} := by
    ext P
    constructor
    · rintro ⟨hS,hI,hR⟩
      exact ⟨hS,hI,by rw [symmetric_idempotent_trace_eq_rank P hS hI,hR]⟩
    · rintro ⟨hS,hI,hT⟩
      refine ⟨hS,hI,?_⟩
      rw [symmetric_idempotent_trace_eq_rank P hS hI] at hT
      exact_mod_cast hT
  rw [hEq]
  exact hSym.inter (hId.inter hTrace)

/-- The actual projection matrix determines its subspace. -/
lemma subspaceProjectionMatrix_injective (n : ℕ) : Function.Injective (subspaceProjectionMatrix n) := by
  intro E F h
  have hr:=congrArg (fun P : Matrix (Fin n) (Fin n) ℝ=>LinearMap.range (Matrix.toEuclideanLin P)) h
  simpa only [subspaceProjectionMatrix_toLin,Submodule.range_starProjection] using hr

/-- A symmetric idempotent is the actual projection matrix of its range. -/
lemma subspaceProjectionMatrix_range {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hSym : P.transpose=P) (hIdem : P*P=P) :
    subspaceProjectionMatrix n (LinearMap.range (Matrix.toEuclideanLin P))=P := by
  have hHerm : P.IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hSym
  have hId : IsIdempotentElem (Matrix.toEuclideanLin P) := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,←Matrix.toLpLin_mul_same,hIdem]
  have hProj : (Matrix.toEuclideanLin P).IsSymmetricProjection :=
    ⟨hId,Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm⟩
  obtain ⟨_,hRange⟩:=LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hProj
  apply Matrix.toEuclideanLin.injective
  rw [subspaceProjectionMatrix_toLin]
  exact hRange.symm

end NumStability.RealProjection

end

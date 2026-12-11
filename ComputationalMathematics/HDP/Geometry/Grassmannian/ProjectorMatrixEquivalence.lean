import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Geometry.Grassmannian.JohnsonLindenstrauss
import Mathlib.Tactic

/-!
# Projection matrices and measurable Euclidean subspaces

Symmetric idempotents with fixed trace are equivalent to actual subspaces of
that dimension. The equivalence preserves the projection-metric Borel structure,
scaled projections and arbitrary orthogonally invariant random realizations in
both directions. The full simultaneous projection bound transfers exactly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.ProjectorMatrixEquivalence
open MeasureTheory
open NumStability.RealProjection
/-- The Borel σ-algebra on the Grassmannian of rank-`m` symmetric idempotent matrices. -/
local instance (n m : ℕ) : MeasurableSpace (ProjectorMatrixGrassmannian.Grassmannian n m) := ProjectorMatrixGrassmannian.grassmannBorel n m
/-- The Borel σ-algebra on the Grassmannian of `m`-dimensional subspaces. -/
local instance (n m : ℕ) : MeasurableSpace (RealSubspace.Grassmannian n m) := RealSubspace.grassmannBorel n m

lemma rank_eq (n m : ℕ) (P : ProjectorMatrixGrassmannian.Grassmannian n m) : P.val.rank = m := by
  have h := P.property.2.2
  rw [symmetric_idempotent_trace_eq_rank P.val P.property.1 P.property.2.1] at h
  exact_mod_cast h

/-- The subspace associated with a rank-`m` projection matrix: the range of the matrix. -/
def toOld (n m : ℕ) (P : ProjectorMatrixGrassmannian.Grassmannian n m) : RealSubspace.Grassmannian n m :=
  ⟨LinearMap.range (Matrix.toEuclideanLin P.val), by
    have h := subspaceProjectionMatrix_rank n (LinearMap.range (Matrix.toEuclideanLin P.val))
    rw [subspaceProjectionMatrix_range P.val P.property.1 P.property.2.1] at h
    exact h.symm.trans (rank_eq n m P)⟩

/-- The orthogonal projection matrix onto an `m`-dimensional subspace. -/
def toMatrix (n m : ℕ) (E : RealSubspace.Grassmannian n m) : ProjectorMatrixGrassmannian.Grassmannian n m :=
  ⟨subspaceProjectionMatrix n E.val, subspaceProjectionMatrix_transpose n E.val,
    subspaceProjectionMatrix_idempotent n E.val, by
      rw [symmetric_idempotent_trace_eq_rank _ (subspaceProjectionMatrix_transpose n E.val)
        (subspaceProjectionMatrix_idempotent n E.val), subspaceProjectionMatrix_rank, E.property]⟩

@[simp] lemma projection_toOld (n m : ℕ) (P : ProjectorMatrixGrassmannian.Grassmannian n m) :
    subspaceProjectionMatrix n (toOld n m P).val = P.val :=
  subspaceProjectionMatrix_range P.val P.property.1 P.property.2.1
@[simp] lemma toMatrix_toOld (n m : ℕ) (P : ProjectorMatrixGrassmannian.Grassmannian n m) :
    toMatrix n m (toOld n m P) = P := by
  apply Subtype.ext
  exact projection_toOld n m P
@[simp] lemma toOld_toMatrix (n m : ℕ) (E : RealSubspace.Grassmannian n m) :
    toOld n m (toMatrix n m E) = E := by
  apply Subtype.ext
  apply subspaceProjectionMatrix_injective n
  exact projection_toOld n m (toMatrix n m E)

/-- The bijection between rank-`m` projection matrices and `m`-dimensional subspaces, given by
`toOld` with inverse `toMatrix`. -/
def underlyingEquiv (n m : ℕ) : ProjectorMatrixGrassmannian.Grassmannian n m ≃ RealSubspace.Grassmannian n m where
  toFun := toOld n m
  invFun := toMatrix n m
  left_inv := toMatrix_toOld n m
  right_inv := toOld_toMatrix n m

lemma oldBorel_comap_toOld (n m : ℕ) :
    (RealSubspace.grassmannBorel n m).comap (toOld n m) = ProjectorMatrixGrassmannian.grassmannBorel n m := by
  rw [RealSubspace.grassmannBorel_eq_projectionMatrixComap, RealSubspace.projectionMatrixComap,
    MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
    ProjectorMatrixGrassmannian.grassmannBorel, ProjectorMatrixGrassmannian.matrixBorel, ← BorelSpace.measurable_eq]
  congr 1
  funext P
  exact projection_toOld n m P

lemma matrixBorel_comap_toMatrix (n m : ℕ) :
    (ProjectorMatrixGrassmannian.grassmannBorel n m).comap (toMatrix n m) = RealSubspace.grassmannBorel n m := by
  rw [ProjectorMatrixGrassmannian.grassmannBorel, ProjectorMatrixGrassmannian.matrixBorel, ← BorelSpace.measurable_eq,
    MeasurableSpace.comap_comp, RealSubspace.grassmannBorel_eq_projectionMatrixComap,
    RealSubspace.projectionMatrixComap, MeasurableSpace.comap_comp]
  rfl

lemma measurable_toOld (n m : ℕ) : Measurable (toOld n m) :=
  Measurable.of_comap_le (le_of_eq (oldBorel_comap_toOld n m))
lemma measurable_toMatrix (n m : ℕ) : Measurable (toMatrix n m) :=
  Measurable.of_comap_le (le_of_eq (matrixBorel_comap_toMatrix n m))

lemma projectedVector_eq (n : ℕ) (P : ProjectorMatrixGrassmannian.RealMatrix n) (x : ProjectorMatrixGrassmannian.Euclidean n) :
    ProjectorMatrixGrassmannian.projectedVector n P x = Matrix.toEuclideanLin P x := rfl

lemma scaledProjection_eq (n m : ℕ) (P : ProjectorMatrixGrassmannian.Grassmannian n m) (x : ProjectorMatrixGrassmannian.Euclidean n) :
    ProjectorMatrixGrassmannian.scaledProjection n m P x = RealSubspace.scaledProjection n m (toOld n m P) x := by
  change _ = Real.sqrt ((n : ℝ) / (m : ℝ)) • (toOld n m P).val.starProjection x
  rw [← subspaceProjectionMatrix_action n (toOld n m P).val x, projection_toOld]
  rfl


lemma matrixBorel_eq (n : ℕ) : ProjectorMatrixGrassmannian.matrixBorel n =
    (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)) := by
  exact (BorelSpace.measurable_eq :
    (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)) =
      borel (Matrix (Fin n) (Fin n) ℝ)).symm

lemma projection_rotate_eq_conjugate (n : ℕ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (E : RealSubspace.Subspace n) :
    subspaceProjectionMatrix n (RealSubspace.rotateSubspace n Q E) =
      ProjectorMatrixGrassmannian.conjugate n Q (subspaceProjectionMatrix n E) := by
  have h := RealSubspace.projectionMatrix_forwardInverseRotation n Q⁻¹ E
  change subspaceProjectionMatrix n (RealSubspace.rotateSubspace n Q E) =
    (Q : Matrix (Fin n) (Fin n) ℝ).transpose.transpose * subspaceProjectionMatrix n E *
      (Q : Matrix (Fin n) (Fin n) ℝ).transpose at h
  simpa only [Matrix.transpose_transpose, ProjectorMatrixGrassmannian.conjugate] using h

lemma uniform_toOld {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → ProjectorMatrixGrassmannian.Grassmannian n m)
    (hE : ProjectorMatrixGrassmannian.UniformRandomProjector n m μ E) :
    RealSubspace.UniformRandomSubspace n m μ (fun ω => toOld n m (E ω)) := by
  constructor
  · exact (measurable_toOld n m).comp hE.1
  · intro Q A hA
    rw [RealSubspace.subspaceBorel_eq_projectionMatrixComap,
      RealSubspace.projectionMatrixComap] at hA
    obtain ⟨S, hS, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hQ : ProjectorMatrixGrassmannian.IsOrthogonal n Q :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
    have hS' : @MeasurableSet (ProjectorMatrixGrassmannian.RealMatrix n)
        (ProjectorMatrixGrassmannian.matrixBorel n) S := by
      exact (matrixBorel_eq n).symm ▸ hS
    have h := hE.2 Q hQ S hS'
    have hl : {ω | (toOld n m (E ω)).val ∈ A} = {ω | (E ω).val ∈ S} := by
      ext ω
      rw [← hpre]
      change subspaceProjectionMatrix n (toOld n m (E ω)).val ∈ S ↔ _
      rw [projection_toOld]
      rfl
    have hr : {ω | RealSubspace.rotateSubspace n Q (toOld n m (E ω)).val ∈ A} =
        {ω | ProjectorMatrixGrassmannian.conjugate n Q (E ω).val ∈ S} := by
      ext ω
      rw [← hpre]
      change subspaceProjectionMatrix n (RealSubspace.rotateSubspace n Q
        (toOld n m (E ω)).val) ∈ S ↔ _
      rw [projection_rotate_eq_conjugate, projection_toOld]
      rfl
    change μ {ω | (toOld n m (E ω)).val ∈ A} =
      μ {ω | RealSubspace.rotateSubspace n Q (toOld n m (E ω)).val ∈ A}
    rw [hl, hr]
    exact h

lemma uniform_toMatrix {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → RealSubspace.Grassmannian n m)
    (hE : RealSubspace.UniformRandomSubspace n m μ E) :
    ProjectorMatrixGrassmannian.UniformRandomProjector n m μ (fun ω => toMatrix n m (E ω)) := by
  constructor
  · exact (measurable_toMatrix n m).comp hE.1
  · intro Q hQ S hS
    let U : Matrix.orthogonalGroup (Fin n) ℝ :=
      ⟨Q, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQ⟩
    have hS' : MeasurableSet S := by
      exact (congrArg (fun s : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) =>
        @MeasurableSet (Matrix (Fin n) (Fin n) ℝ) s S) (matrixBorel_eq n)).mp hS
    let A : Set (RealSubspace.Subspace n) := (subspaceProjectionMatrix n) ⁻¹' S
    have hA : @MeasurableSet (RealSubspace.Subspace n) (RealSubspace.subspaceBorel n) A :=
      hS'.preimage (RealSubspace.measurable_projectionMatrix_operatorBorel n)
    have h := hE.2 U A hA
    change μ {ω | subspaceProjectionMatrix n (E ω).val ∈ S} =
      μ {ω | subspaceProjectionMatrix n (RealSubspace.rotateSubspace n U (E ω).val) ∈ S} at h
    simp_rw [projection_rotate_eq_conjugate] at h
    exact h

lemma uniform_iff_toOld {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (μ : Measure Ω) (E : Ω → ProjectorMatrixGrassmannian.Grassmannian n m) :
    ProjectorMatrixGrassmannian.UniformRandomProjector n m μ E ↔
      RealSubspace.UniformRandomSubspace n m μ (fun ω => toOld n m (E ω)) := by
  constructor
  · exact uniform_toOld n m μ E
  · intro h
    have h' := uniform_toMatrix n m μ (fun ω => toOld n m (E ω)) h
    simpa only [toMatrix_toOld] using h'

/-- Exact mathematical transport of the full simultaneous JL bound. -/
theorem johnsonLindenstrauss_of_uniformRandomProjector :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n N : ℕ), 0 < n → 0 < N →
      ∀ X : Finset (ProjectorMatrixGrassmannian.Euclidean n), X.card = N →
      ∀ ε : ℝ, 0 < ε →
      ∀ m : ℕ, 0 < m → m ≤ n → (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Ω → ProjectorMatrixGrassmannian.Grassmannian n m),
        ProjectorMatrixGrassmannian.UniformRandomProjector n m μ E →
        1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤ μ.real
          {ω | ∀ x ∈ X, ∀ y ∈ X,
            (1 - ε) * ‖x - y‖ ≤
              ‖ProjectorMatrixGrassmannian.scaledProjection n m (E ω) x -
                ProjectorMatrixGrassmannian.scaledProjection n m (E ω) y‖ ∧
            ‖ProjectorMatrixGrassmannian.scaledProjection n m (E ω) x -
              ProjectorMatrixGrassmannian.scaledProjection n m (E ω) y‖ ≤ (1 + ε) * ‖x - y‖} := by
  obtain ⟨C, c, hC, hc, hJL⟩ := RealSubspace.johnsonLindenstrauss_of_uniformRandomSubspace
  refine ⟨C, c, hC, hc, ?_⟩
  intro n N hn hN X hX ε hε m hm hmn hdim Ω _ μ _ E hE
  have h := hJL n N hn hN X hX ε hε m hm hmn hdim Ω μ
    (fun ω => toOld n m (E ω)) (uniform_toOld n m μ E hE)
  simpa only [scaledProjection_eq] using h

end NumStability.HDP.ProjectorMatrixEquivalence

import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMatrix
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import Mathlib.Tactic

/-!
# Genuine Haar laws on actual real subspaces

The range of a conjugated coordinate projection has its exact dimension and
actual projection matrix. Its Haar pushforward is an operator-Borel probability
law invariant under forward orthogonal rotations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.RealSubspace
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection

/-- The Borel σ-algebra on real subspaces for the topology of their orthogonal projections. -/
local instance haarLawSubspaceBorelInstance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n

/-- The actual range of a Haar-rotated coordinate projection. -/
def canonicalHaarSubspace {n : ℕ} (I : Finset (Fin n)) (U : RealOrthogonalGroup n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U))

/-- The actual subspace orthogonal projection is the sampled conjugated coordinate matrix. -/
lemma canonicalHaarSubspace_projection {n : ℕ} (I : Finset (Fin n)) (U : RealOrthogonalGroup n) :
    subspaceProjectionMatrix n (canonicalHaarSubspace I U)=conjugatedCoordinateProjectionMatrix I U :=
  subspaceProjectionMatrix_range _ (conjugatedCoordinateProjectionMatrix_transpose I U) (conjugatedCoordinateProjectionMatrix_sq I U)

/-- Every sampled canonical Haar subspace has the exact coordinate-block dimension. -/
lemma canonicalHaarSubspace_dimension {n : ℕ} (I : Finset (Fin n)) (U : RealOrthogonalGroup n) :
    Module.finrank ℝ (canonicalHaarSubspace I U)=I.card := by
  have h:=subspaceProjectionMatrix_rank n (canonicalHaarSubspace I U)
  rw [canonicalHaarSubspace_projection,conjugatedCoordinateProjectionMatrix_rank] at h
  exact h.symm

/-- The actual Haar subspace map is measurable in operator-projection Borel. -/
lemma measurable_canonicalHaarSubspace {n : ℕ} (I : Finset (Fin n)) :
    Measurable (canonicalHaarSubspace I) := by
  change @Measurable (NumStability.RealOrthogonalGroup n) (Subspace n)
    inferInstance (subspaceBorel n) (canonicalHaarSubspace I)
  rw [subspaceBorel_eq_projectionMatrixComap]
  apply measurable_comap_iff.mpr
  simpa only [Function.comp_def,canonicalHaarSubspace_projection] using
    (continuous_conjugatedCoordinateProjectionMatrix I).measurable

/-- A genuine orthogonal Haar pushforward probability on actual subspaces. -/
def canonicalHaarSubspaceLaw {n : ℕ} (I : Finset (Fin n)) : Measure (Subspace n) :=
  Measure.map (canonicalHaarSubspace I) (NumStability.normalizedOrthogonalHaar n)

/-- The canonical Haar subspace law is a probability measure. -/
instance canonicalHaarSubspaceLaw_probability {n : ℕ} (I : Finset (Fin n)) :
    IsProbabilityMeasure (canonicalHaarSubspaceLaw I) :=
  (NumStability.normalizedOrthogonalHaar n).isProbabilityMeasure_map
    (measurable_canonicalHaarSubspace I).aemeasurable

/-- The actual canonical subspace law is invariant under every forward
orthogonal rotation. -/
lemma canonicalHaarSubspaceLaw_invariant {n : ℕ} (I : Finset (Fin n))
    (V : NumStability.RealOrthogonalGroup n) :
    Measure.map (rotateSubspace n V) (canonicalHaarSubspaceLaw I)=canonicalHaarSubspaceLaw I := by
  have hComp : rotateSubspace n V ∘ canonicalHaarSubspace I=
      canonicalHaarSubspace I ∘ (fun U : NumStability.RealOrthogonalGroup n=>U*V⁻¹) := by
    funext U
    apply subspaceProjectionMatrix_injective n
    have hCov : subspaceProjectionMatrix n (rotateSubspace n V (canonicalHaarSubspace I U))=
        ((V⁻¹ : NumStability.RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ).transpose*
          conjugatedCoordinateProjectionMatrix I U*
          ((V⁻¹ : NumStability.RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [inv_inv,canonicalHaarSubspace_projection] using
        projectionMatrix_forwardInverseRotation n V⁻¹ (canonicalHaarSubspace I U)
    change subspaceProjectionMatrix n (rotateSubspace n V (canonicalHaarSubspace I U))=
      subspaceProjectionMatrix n (canonicalHaarSubspace I (U*V⁻¹))
    rw [hCov,canonicalHaarSubspace_projection,conjugatedCoordinateProjectionMatrix_mul]
  have hR : Measurable (fun U : NumStability.RealOrthogonalGroup n=>U*V⁻¹) := by fun_prop
  rw [canonicalHaarSubspaceLaw,Measure.map_map (measurable_rotateSubspace n V)
    (measurable_canonicalHaarSubspace I),hComp,←Measure.map_map (measurable_canonicalHaarSubspace I) hR,
    MeasureTheory.map_mul_right_eq_self]

/-- The canonical Haar law is supported on subspaces of its exact dimension. -/
lemma canonicalHaarSubspaceLaw_dimension {n : ℕ} (I : Finset (Fin n)) :
    ∀ᵐ (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ∂canonicalHaarSubspaceLaw I,Module.finrank ℝ E=I.card := by
  have hDimMeas : MeasurableSet {E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) |
      Module.finrank ℝ E=I.card} := by
    have hSet : {E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) | Module.finrank ℝ E=I.card}=
        (subspaceProjectionMatrix n)⁻¹'
          {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P ∧ P*P=P ∧ P.rank=I.card} := by
      ext E
      simp only [Set.mem_ofPred_eq,Set.mem_preimage,subspaceProjectionMatrix_transpose,
        subspaceProjectionMatrix_idempotent,subspaceProjectionMatrix_rank,true_and]
    rw [hSet]
    exact (measurableSet_rank_projection n I.card).preimage (measurable_projectionMatrix_operatorBorel n)
  apply (ae_map_iff (measurable_canonicalHaarSubspace I).aemeasurable hDimMeas).mpr
  exact Filter.Eventually.of_forall (canonicalHaarSubspace_dimension I)

end NumStability.HDP.RealSubspace
end

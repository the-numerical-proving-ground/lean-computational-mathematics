import ComputationalMathematics.HDP.Geometry.Grassmannian.Defs
import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Projection matrices and operator-norm Borel subspaces

The matrix and continuous-operator observations of an actual subspace are
related by a linear homeomorphism. Their induced Borel structures agree, and
orthogonal changes of coordinates act measurably in the operator model.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.RealSubspace
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection

/-- The Borel σ-algebra `subspaceBorel n` on subspaces of `n`-dimensional Euclidean space. -/
local instance projectionMatrixSubspaceBorelInstance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n

/-- The coordinate-matrix comap, retained as a comparison with the intrinsic
operator-projection Borel structure, without registering a competing instance. -/
@[instance_reducible]
def projectionMatrixComap (n : ℕ) : MeasurableSpace (Subspace n) :=
  MeasurableSpace.comap (subspaceProjectionMatrix n) inferInstance

/-- Finite real matrices and Euclidean continuous linear operators are related
by a linear homeomorphism, with operator norm on the codomain. -/
def matrixOperatorContinuousLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Euclidean n →L[ℝ] Euclidean n) :=
  ((Matrix.toEuclideanLin : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ]
      (Euclidean n →ₗ[ℝ] Euclidean n)).trans
    (LinearMap.toContinuousLinearMap : (Euclidean n →ₗ[ℝ] Euclidean n) ≃ₗ[ℝ]
      (Euclidean n →L[ℝ] Euclidean n))).toContinuousLinearEquiv

/-- The actual projection matrix maps to the actual ambient orthogonal operator. -/
lemma matrixOperatorContinuousLinearEquiv_projection (n : ℕ) (E : Subspace n) :
    matrixOperatorContinuousLinearEquiv n (subspaceProjectionMatrix n E)=
      projectionOperator n E := by
  apply ContinuousLinearMap.ext
  intro z
  change Matrix.toEuclideanLin (subspaceProjectionMatrix n E) z=E.starProjection z
  exact subspaceProjectionMatrix_action n E z

/-- Operator-projection Borel is exactly the actual projection-matrix comap. -/
theorem subspaceBorel_eq_projectionMatrixComap (n : ℕ) :
    subspaceBorel n=projectionMatrixComap n := by
  have hComp : projectionOperator n=
      matrixOperatorContinuousLinearEquiv n ∘ subspaceProjectionMatrix n := by
    funext E
    exact (matrixOperatorContinuousLinearEquiv_projection n E).symm
  have hHomeo : MeasurableSpace.comap (matrixOperatorContinuousLinearEquiv n)
      (borel (Euclidean n →L[ℝ] Euclidean n))=
      (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)) := by
    have hBorel : (inferInstance : MeasurableSpace (Euclidean n →L[ℝ] Euclidean n))=
        borel (Euclidean n →L[ℝ] Euclidean n) := BorelSpace.measurable_eq
    simpa only [hBorel] using!
      (matrixOperatorContinuousLinearEquiv n).toHomeomorph.measurableEmbedding.comap_eq
  rw [subspaceBorel,subspaceTopology,borel_comap,hComp,←MeasurableSpace.comap_comp,hHomeo]
  rfl

/-- The same equality holds for relative Borel on fixed-dimensional subspaces. -/
theorem grassmannBorel_eq_projectionMatrixComap (n m : ℕ) :
    grassmannBorel n m=(projectionMatrixComap n).comap
      (Subtype.val : Grassmannian n m → Subspace n) := by
  rw [grassmannBorel,subspaceBorel_eq_projectionMatrixComap]

/-- Actual projection matrices are measurable in operator-projection Borel. -/
lemma measurable_projectionMatrix_operatorBorel (n : ℕ) :
    @Measurable (Subspace n) (Matrix (Fin n) (Fin n) ℝ)
      (subspaceBorel n) inferInstance (subspaceProjectionMatrix n) := by
  rw [subspaceBorel_eq_projectionMatrixComap]
  exact comap_measurable _

private def inverseRotateSubspace (n : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (E : Subspace n) : Subspace n :=
  E.map (NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U⁻¹).toLinearEquiv.toLinearMap

private lemma forwardInverseRotation_eq_inverseRotation (n : ℕ)
    (U : NumStability.RealOrthogonalGroup n) (E : Subspace n) :
    rotateSubspace n U⁻¹ E=inverseRotateSubspace n U E := by
  unfold rotateSubspace inverseRotateSubspace
  congr 1

/-- Forward rotation at the inverse orthogonal element conjugates the actual
projection matrix by the original element. -/
lemma projectionMatrix_forwardInverseRotation (n : ℕ)
    (U : NumStability.RealOrthogonalGroup n) (E : Subspace n) :
    subspaceProjectionMatrix n (rotateSubspace n U⁻¹ E)=
      (U : Matrix (Fin n) (Fin n) ℝ).transpose*subspaceProjectionMatrix n E*
        (U : Matrix (Fin n) (Fin n) ℝ) := by
  rw [forwardInverseRotation_eq_inverseRotation]
  exact subspaceProjectionMatrix_rotation n E U

/-- Forward orthogonal rotation is measurable for the operator-projection
Borel structure. -/
lemma measurable_rotateSubspace (n : ℕ) (U : NumStability.RealOrthogonalGroup n) :
    @Measurable (Subspace n) (Subspace n) (subspaceBorel n) (subspaceBorel n)
      (rotateSubspace n U) := by
  rw [subspaceBorel_eq_projectionMatrixComap]
  apply measurable_comap_iff.mpr
  let conjU : Matrix (Fin n) (Fin n) ℝ→Matrix (Fin n) (Fin n) ℝ :=fun A=>
    ((U⁻¹ : NumStability.RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ).transpose*A*((U⁻¹ : NumStability.RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ)
  have hComp : subspaceProjectionMatrix n ∘ rotateSubspace n U=
      conjU ∘ subspaceProjectionMatrix n := by
    funext E
    simpa only [Function.comp_def,conjU,inv_inv] using
      projectionMatrix_forwardInverseRotation n U⁻¹ E
  rw [hComp]
  have hConj : Measurable conjU := by dsimp [conjU];fun_prop
  exact hConj.comp (comap_measurable (subspaceProjectionMatrix n))

end NumStability.HDP.RealSubspace
end

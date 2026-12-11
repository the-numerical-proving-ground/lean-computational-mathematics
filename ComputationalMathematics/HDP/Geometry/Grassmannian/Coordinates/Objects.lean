import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorCanonicalLaw
import ComputationalMathematics.HDP.Geometry.Grassmannian.CoordinateMetric
import ComputationalMathematics.HDP.Geometry.Grassmannian.Characterizations

/-!
# Equivalent models of the Grassmannian

Rank-`k` orthogonal projector matrices in coordinates, projector matrices and `k`-dimensional
subspaces of `ℝⁿ` are identified by explicit measurable equivalences, with orthogonality and
conjugation transported between the models.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.RealProjection

lemma projector_iff (n k : ℕ) (A : Mat n) : Projector n k A ↔ NumStability.HDP.ProjectorMatrixGrassmannian.IsProjector n k A := by
  simp only [Projector, NumStability.HDP.ProjectorMatrixGrassmannian.IsProjector, Matrix.trace, Matrix.diag]
  constructor
  · rintro ⟨hs, hi, ht⟩
    exact ⟨Matrix.ext (fun i j => (hs i j).symm), Matrix.ext hi, ht⟩
  · rintro ⟨hs, hi, ht⟩
    exact ⟨fun i j => (congrFun (congrFun hs j) i),
      fun i j => congrFun (congrFun hi i) j, ht⟩

/-- A coordinate rank-`k` orthogonal projector, viewed as a projector matrix. -/
def toProjector (n k : ℕ) (A : Grassmannian n k) : NumStability.HDP.ProjectorMatrixGrassmannian.Grassmannian n k :=
  ⟨A.val, (projector_iff n k A.val).mp A.property⟩
/-- A rank-`k` projector matrix, viewed as a coordinate orthogonal projector. -/
def fromProjector (n k : ℕ) (A : NumStability.HDP.ProjectorMatrixGrassmannian.Grassmannian n k) : Grassmannian n k :=
  ⟨A.val, (projector_iff n k A.val).mpr A.property⟩
@[simp] lemma from_toProjector (n k : ℕ) (A : Grassmannian n k) :
    fromProjector n k (toProjector n k A) = A := rfl
@[simp] lemma to_fromProjector (n k : ℕ) (A : NumStability.HDP.ProjectorMatrixGrassmannian.Grassmannian n k) :
    toProjector n k (fromProjector n k A) = A := rfl

/-- The σ-algebra `grassmannBorel n k` on rank-`k` projector matrices. -/
local instance (n k : ℕ) : MeasurableSpace (NumStability.HDP.ProjectorMatrixGrassmannian.Grassmannian n k) := NumStability.HDP.ProjectorMatrixGrassmannian.grassmannBorel n k
/-- The relative Borel σ-algebra on `k`-dimensional subspaces of `ℝⁿ`. -/
local instance (n k : ℕ) : MeasurableSpace (NumStability.HDP.RealSubspace.Grassmannian n k) := NumStability.HDP.RealSubspace.grassmannBorel n k
/-- The projection metric on `k`-dimensional subspaces of `ℝⁿ`. -/
local instance (n k : ℕ) : MetricSpace (NumStability.HDP.RealSubspace.Grassmannian n k) := NumStability.HDP.RealSubspace.ProjectionMetric.grassmannMetric n k

lemma measurable_toProjector (n k : ℕ) : Measurable (toProjector n k) := by
  exact measurable_comap_iff.mpr (comap_measurable Subtype.val)
lemma measurable_fromProjector (n k : ℕ) : Measurable (fromProjector n k) := by
  exact measurable_comap_iff.mpr (comap_measurable Subtype.val)

/-- The `k`-dimensional subspace corresponding to a coordinate orthogonal projector. -/
def toOld (n k : ℕ) (A : Grassmannian n k) : NumStability.HDP.RealSubspace.Grassmannian n k :=
  NumStability.HDP.ProjectorMatrixEquivalence.toOld n k (toProjector n k A)
/-- The coordinate orthogonal projector onto a `k`-dimensional subspace `E`. -/
def fromOld (n k : ℕ) (E : NumStability.HDP.RealSubspace.Grassmannian n k) : Grassmannian n k :=
  fromProjector n k (NumStability.HDP.ProjectorMatrixEquivalence.toMatrix n k E)
@[simp] lemma from_toOld (n k : ℕ) (A : Grassmannian n k) : fromOld n k (toOld n k A) = A := by
  simp [fromOld, toOld]
@[simp] lemma to_fromOld (n k : ℕ) (E : NumStability.HDP.RealSubspace.Grassmannian n k) : toOld n k (fromOld n k E) = E := by
  simp [fromOld, toOld]

/-- The equivalence between coordinate rank-`k` projectors and `k`-dimensional subspaces of `ℝⁿ`. -/
def equivalence (n k : ℕ) : Grassmannian n k ≃ NumStability.HDP.RealSubspace.Grassmannian n k where
  toFun := toOld n k
  invFun := fromOld n k
  left_inv := from_toOld n k
  right_inv := to_fromOld n k

lemma measurable_toOld (n k : ℕ) : Measurable (toOld n k) :=
  (NumStability.HDP.ProjectorMatrixEquivalence.measurable_toOld n k).comp (measurable_toProjector n k)
lemma measurable_fromOld (n k : ℕ) : Measurable (fromOld n k) :=
  (measurable_fromProjector n k).comp (NumStability.HDP.ProjectorMatrixEquivalence.measurable_toMatrix n k)

lemma orthogonal_iff (n : ℕ) (Q : Mat n) : Orthogonal n Q ↔ NumStability.HDP.ProjectorMatrixGrassmannian.IsOrthogonal n Q := by
  simp only [Orthogonal, NumStability.HDP.ProjectorMatrixGrassmannian.IsOrthogonal]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩
lemma conjugate_eq (n : ℕ) (Q A : Mat n) : Conjugate n Q A = NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q A := rfl

lemma invariant_iff_uniform {Ω : Type u} [MeasurableSpace Ω] (n k : ℕ)
    (μ : Measure Ω) (X : Ω → Grassmannian n k) (hX : Measurable X) :
    Invariant n k μ X ↔ NumStability.HDP.ProjectorMatrixGrassmannian.UniformRandomProjector n k μ (fun ω => toProjector n k (X ω)) := by
  constructor
  · intro h
    refine ⟨(measurable_toProjector n k).comp hX, ?_⟩
    intro Q hQ B hB
    exact h Q ((orthogonal_iff n Q).mpr hQ) B hB
  · intro h Q hQ B hB
    exact h.2 Q ((orthogonal_iff n Q).mp hQ) B hB

lemma invariant_iff_hasLaw {Ω : Type u} [MeasurableSpace Ω] (n k : ℕ) (hk : k ≤ n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Grassmannian n k)
    (hX : Measurable X) : Invariant n k μ X ↔
    HasLaw (fun ω => toOld n k (X ω)) (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n k hk) μ := by
  rw [invariant_iff_uniform n k μ X hX, NumStability.HDP.ProjectorMatrixEquivalence.uniform_iff_toOld]
  have hm := (measurable_toOld n k).comp hX
  have he := NumStability.HDP.RealSubspace.hasLaw_intrinsic_iff_all_borel_rotations n k hk μ _ hm
  exact ⟨fun h => he.mpr h.2, fun h => ⟨hm, he.mp h⟩⟩

/-- Full equality of the prescribed coordinate observation law, rather than
moments, isotropy or a chosen sampler. -/
lemma invariant_iff_matrix_hasLaw {Ω : Type u} [MeasurableSpace Ω]
    (n k : ℕ) (hk : k ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Grassmannian n k) (hX : Measurable X) :
    Invariant n k μ X ↔ HasLaw (fun ω => (X ω).val)
      (NumStability.HDP.Matrix.Projection.haarProjectionLaw
        (NumStability.EuclideanProjection.firstCoordinates n k hk)) μ := by
  rw [invariant_iff_uniform n k μ X hX,
    NumStability.HDP.ProjectorMatrixGrassmannian.CanonicalLaw.uniformRandomProjector_iff_hasLaw_canonical n k hk]
  exact ⟨fun h => h.2, fun h => ⟨(measurable_toProjector n k).comp hX, h⟩⟩

/-- Literal symmetry/idempotence/trace-k implies actual range dimension k. -/
lemma raw_range_finrank (n k : ℕ) (A : Grassmannian n k) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A.val)) = k :=
  (toOld n k A).property

lemma distance_eq_operatorNorm (n : ℕ) (A B : Mat n) :
    Distance n A B = NumStability.realMatrixOperatorNorm (A - B) := by
  symm
  exact NumStability.realMatrixOperatorNorm_eq_coordinate_sSup (A - B)

lemma distance_eq_old (n k : ℕ) (A B : Grassmannian n k) :
    Distance n A.val B.val = dist (toOld n k A) (toOld n k B) := by
  rw [NumStability.HDP.RealSubspace.ProjectionMetric.grassmannMetric_dist, NumStability.HDP.RealSubspace.projectionDistance,
    distance_eq_operatorNorm]
  have hmatrix : NumStability.realMatrixContinuousLinearMap (A.val - B.val) =
      NumStability.HDP.RealSubspace.projectionOperator n (toOld n k A).val - NumStability.HDP.RealSubspace.projectionOperator n (toOld n k B).val := by
    apply ContinuousLinearMap.ext
    intro x
    change Matrix.toEuclideanLin (A.val - B.val) x = _
    rw [map_sub, LinearMap.sub_apply]
    have ha := subspaceProjectionMatrix_action n (toOld n k A).val x
    have hb := subspaceProjectionMatrix_action n (toOld n k B).val x
    rw [show subspaceProjectionMatrix n (toOld n k A).val = A.val from NumStability.HDP.ProjectorMatrixEquivalence.projection_toOld n k _] at ha
    rw [show subspaceProjectionMatrix n (toOld n k B).val = B.val from NumStability.HDP.ProjectorMatrixEquivalence.projection_toOld n k _] at hb
    rw [ha, hb]
    rfl
  exact congrArg norm hmatrix

lemma admissible_eq_old (n k : ℕ) (f : Grassmannian n k → ℝ) :
    Admissible f = NumStability.HDP.Metric.LipschitzConstants.nonnegativeAdmissible
      (fun E => f (fromOld n k E)) := by
  ext L
  constructor
  · rintro ⟨hL, h⟩
    refine ⟨hL, ?_⟩
    intro E F
    simpa only [Real.dist_eq, distance_eq_old, to_fromOld] using h (fromOld n k E) (fromOld n k F)
  · rintro ⟨hL, h⟩
    refine ⟨hL, ?_⟩
    intro A B
    simpa only [Real.dist_eq, from_toOld, ← distance_eq_old] using h (toOld n k A) (toOld n k B)

end NumStability.HDP.Geometry.Grassmannian.Coordinates

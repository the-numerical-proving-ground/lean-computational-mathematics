import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTranslationDerivative
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentIsometry
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewOrthonormalBasis

/-!
# Canonical invariant fields and orthonormal tangent bases

The canonical fields are abbreviations of the builtin left-invariant vector fields,
with their inputs obtained through the inverse of the left readout at the identity.
Their values are identified with the inverse of the tangent isometry of the induced
metric, so the transported basis is an orthonormal basis of each tangent space. No
curvature or Ricci assertion is made in this module.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentFrame

open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalSmoothGroup OrthogonalTranslationDerivative
  FrobeniusInducedMetric FrobeniusTangentIsometry

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n
/-- The charted-space structure on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

local instance orthogonalOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Matrix.orthogonalGroup (Fin n) ℝ) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the orthogonal group. -/
local instance orthogonalTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)).toTopologicalSpace
local instance specialOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Frobenius.SpecialOrthogonal n) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the special orthogonal group. -/
local instance specialTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)).toTopologicalSpace

/-- The builtin left-invariant field whose value at the identity has inclusion-derivative
image the skew matrix K. No independent vector field is created. -/
abbrev orthogonalFrame {n : ℕ} (K : Skew n) :
    Matrix.orthogonalGroup (Fin n) ℝ → Skew n :=
  fun A => mulInvariantVectorField (I := 𝓘(ℝ, Skew n))
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K :
      GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) A

/-- The same builtin field abbreviation on the special orthogonal group. -/
abbrev specialFrame {n : ℕ} (K : Skew n) : Frobenius.SpecialOrthogonal n → Skew n :=
  fun A => mulInvariantVectorField (I := 𝓘(ℝ, Skew n))
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K :
      GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) A

theorem orthogonalIdentityReadout_inverse_image {n : ℕ} (K : Skew n) :
    orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ)
      ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K) = K.val := by
  have h := congrArg Subtype.val
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).apply_symm_apply K)
  change (1 : Mat n).transpose * orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ)
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K) = K.val at h
  simpa only [Matrix.transpose_one, one_mul] using h

theorem specialIdentityReadout_inverse_image {n : ℕ} (K : Skew n) :
    specialDerivative (1 : Frobenius.SpecialOrthogonal n)
      ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K) = K.val := by
  have h := congrArg Subtype.val
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).apply_symm_apply K)
  change (1 : Mat n).transpose * specialDerivative (1 : Frobenius.SpecialOrthogonal n)
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K) = K.val at h
  simpa only [Matrix.transpose_one, one_mul] using h

theorem orthogonalFrame_image {n : ℕ} (K : Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDerivative A (orthogonalFrame K A) = (A : Mat n) * K.val :=
  (orthogonalDerivative_mulInvariantVectorField _ A).trans
    (congrArg ((A : Mat n) * ·) (orthogonalIdentityReadout_inverse_image K))

theorem specialFrame_image {n : ℕ} (K : Skew n) (A : Frobenius.SpecialOrthogonal n) :
    specialDerivative A (specialFrame K A) = (A : Mat n) * K.val :=
  (specialDerivative_mulInvariantVectorField _ A).trans
    (congrArg ((A : Mat n) * ·) (specialIdentityReadout_inverse_image K))

theorem orthogonalFrame_readout {n : ℕ} (K : Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalLeftReadout A (orthogonalFrame K A) = K := by
  apply Subtype.ext
  rw [orthogonalLeftReadout_val, orthogonalFrame_image, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property, one_mul]

theorem specialFrame_readout {n : ℕ} (K : Skew n) (A : Frobenius.SpecialOrthogonal n) :
    specialLeftReadout A (specialFrame K A) = K := by
  have hleft : (A : Mat n).transpose * (A : Mat n) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (Frobenius.toO n A).property
  apply Subtype.ext
  rw [specialLeftReadout_val, specialFrame_image, ← Matrix.mul_assoc, hleft, one_mul]

theorem orthogonalFrame_eq_readout_symm {n : ℕ} (K : Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalFrame K A = (orthogonalLeftReadout A).symm K := by
  apply (orthogonalLeftReadout A).injective
  rw [orthogonalFrame_readout, ContinuousLinearEquiv.apply_symm_apply]

theorem specialFrame_eq_readout_symm {n : ℕ} (K : Skew n)
    (A : Frobenius.SpecialOrthogonal n) :
    specialFrame K A = (specialLeftReadout A).symm K := by
  apply (specialLeftReadout A).injective
  rw [specialFrame_readout, ContinuousLinearEquiv.apply_symm_apply]

theorem orthogonalFrame_metric_inner {n : ℕ} (K L : Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalMetric n).inner A (orthogonalFrame K A) (orthogonalFrame L A) =
      inner ℝ K L := by
  rw [← orthogonalReadout_inner, orthogonalFrame_readout, orthogonalFrame_readout]

theorem specialFrame_metric_inner {n : ℕ} (K L : Skew n)
    (A : Frobenius.SpecialOrthogonal n) :
    (specialMetric n).inner A (specialFrame K A) (specialFrame L A) = inner ℝ K L := by
  rw [← specialReadout_inner, specialFrame_readout, specialFrame_readout]

/- Each metric-sensitive declaration uses the identical literal local
RiemannianBundle witness carried by the public tangent isometry. The fixed
Skew model retains its original Frobenius norm. -/
open scoped Bundle

theorem orthogonalFrame_eq_tangentIsometry_symm {n : ℕ} (K : Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    (orthogonalFrame K A : TangentSpace (𝓘(ℝ, Skew n)) A) = (orthogonalTangentIsometry A).symm K := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact orthogonalFrame_eq_readout_symm K A

theorem orthogonalFrame_metric_norm {n : ℕ} (K : Skew n) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    @norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ (orthogonalFrame K A) = ‖K‖ := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  have h := congrArg
    (fun v : TangentSpace (𝓘(ℝ, Skew n)) A =>
      @norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ v)
    (orthogonalFrame_eq_tangentIsometry_symm K A)
  exact h.trans ((orthogonalTangentIsometry A).symm.norm_map K)

theorem orthogonalFrame_of_tangentIsometry {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    (orthogonalFrame (orthogonalTangentIsometry A v) A : TangentSpace (𝓘(ℝ, Skew n)) A) = v := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  rw [orthogonalFrame_eq_tangentIsometry_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Transport the normalized skew basis through the inverse tangent isometry of the
induced metric, giving an orthonormal basis of the tangent space. -/
def orthogonalTangentBasis {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    OrthonormalBasis (SkewOrthonormalBasis.UpperPair n) ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact (SkewOrthonormalBasis.basis n).map (orthogonalTangentIsometry A).symm

theorem orthogonalTangentBasis_apply {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : SkewOrthonormalBasis.UpperPair n) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    orthogonalTangentBasis A p = (orthogonalFrame (SkewOrthonormalBasis.basis n p) A : TangentSpace (𝓘(ℝ, Skew n)) A) := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  change (orthogonalTangentIsometry A).symm (SkewOrthonormalBasis.basis n p) = _
  exact (orthogonalFrame_eq_tangentIsometry_symm _ A).symm


theorem specialFrame_eq_tangentIsometry_symm {n : ℕ} (K : Skew n)
    (A : Frobenius.SpecialOrthogonal n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    (specialFrame K A : TangentSpace (𝓘(ℝ, Skew n)) A) = (specialTangentIsometry A).symm K := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact specialFrame_eq_readout_symm K A

theorem specialFrame_metric_norm {n : ℕ} (K : Skew n) (A : Frobenius.SpecialOrthogonal n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    @norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ (specialFrame K A) = ‖K‖ := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  have h := congrArg
    (fun v : TangentSpace (𝓘(ℝ, Skew n)) A =>
      @norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ v)
    (specialFrame_eq_tangentIsometry_symm K A)
  exact h.trans ((specialTangentIsometry A).symm.norm_map K)

theorem specialFrame_of_tangentIsometry {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    (specialFrame (specialTangentIsometry A v) A : TangentSpace (𝓘(ℝ, Skew n)) A) = v := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  rw [specialFrame_eq_tangentIsometry_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Transport the normalized skew basis through the inverse tangent isometry of the
induced metric, giving an orthonormal basis of the tangent space. -/
def specialTangentBasis {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    OrthonormalBasis (SkewOrthonormalBasis.UpperPair n) ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact (SkewOrthonormalBasis.basis n).map (specialTangentIsometry A).symm

theorem specialTangentBasis_apply {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (p : SkewOrthonormalBasis.UpperPair n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    specialTangentBasis A p = (specialFrame (SkewOrthonormalBasis.basis n p) A : TangentSpace (𝓘(ℝ, Skew n)) A) := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  change (specialTangentIsometry A).symm (SkewOrthonormalBasis.basis n p) = _
  exact (specialFrame_eq_tangentIsometry_symm _ A).symm


end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentFrame

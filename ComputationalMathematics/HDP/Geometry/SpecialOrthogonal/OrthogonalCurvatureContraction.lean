import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentFrame
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantCurvature
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewFrobeniusConnectionAlgebra

/-!
# Contraction of the projected curvature on the canonical tangent frame

The curvature is the projected derivative commutator built from the manifold Lie
bracket. The finite sum runs over the orthonormal tangent basis of the induced metric
and the canonical left-invariant extensions.
Its coefficient is real (n−2)/4 in every natural matrix dimension.
Tensoriality, extension independence, and identification with standard Ricci
tensor contraction are separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalCurvatureContraction

open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  FrobeniusInducedMetric FrobeniusTangentIsometry OrthogonalTangentFrame
  OrthogonalInvariantCurvature

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n
/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n

local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.isManifold n
local instance orthogonalOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Matrix.orthogonalGroup (Fin n) ℝ) := IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the orthogonal group given by its tangent bundle
core. -/
local instance orthogonalTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)).toTopologicalSpace
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Frobenius.SpecialOrthogonal n) := IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the special orthogonal group given by its tangent
bundle core. -/
local instance specialTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)).toTopologicalSpace

theorem orthogonalCurvature_frame_metric {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (K L M N : Skew n) :
    (orthogonalMetric n).inner A
      (orthogonalCurvature (orthogonalFrame K) (orthogonalFrame L) (orthogonalFrame M) A)
      (orthogonalFrame N A) =
    (-1 / 4 : ℝ) * inner ℝ
      (SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator K.val L.val) M.val) N.val := by
  have h := orthogonalDerivative_curvature_invariant
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K)
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm L)
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm M) A
  rw [orthogonalIdentityReadout_inverse_image, orthogonalIdentityReadout_inverse_image,
    orthogonalIdentityReadout_inverse_image] at h
  change inner ℝ
    (orthogonalDerivative A
      (orthogonalCurvature (orthogonalFrame K) (orthogonalFrame L) (orthogonalFrame M) A))
    (orthogonalDerivative A (orthogonalFrame N A)) = _
  rw [h, orthogonalFrame_image, real_inner_smul_left,
    FrobeniusMultiplication.inner_mul_left (A : Mat n) A.property]

theorem specialCurvature_frame_metric {n : ℕ}
    (A : Frobenius.SpecialOrthogonal n) (K L M N : Skew n) :
    (specialMetric n).inner A
      (specialCurvature (specialFrame K) (specialFrame L) (specialFrame M) A)
      (specialFrame N A) =
    (-1 / 4 : ℝ) * inner ℝ
      (SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator K.val L.val) M.val) N.val := by
  have h := specialDerivative_curvature_invariant
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K)
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm L)
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm M) A
  rw [specialIdentityReadout_inverse_image, specialIdentityReadout_inverse_image,
    specialIdentityReadout_inverse_image] at h
  change inner ℝ
    (specialDerivative A
      (specialCurvature (specialFrame K) (specialFrame L) (specialFrame M) A))
    (specialDerivative A (specialFrame N A)) = _
  rw [h, specialFrame_image, real_inner_smul_left,
    FrobeniusMultiplication.inner_mul_left (A : Mat n) (Frobenius.toO n A).property]

open scoped Bundle

/-- Contract the projected curvature in the standard diagonal order over the
orthonormal tangent basis and the canonical fields. -/
theorem orthogonalCurvature_frame_contraction {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (K : Skew n) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    (∑ p : SkewOrthonormalBasis.UpperPair n,
      (orthogonalMetric n).inner A
        (orthogonalCurvature (orthogonalFrame (SkewOrthonormalBasis.basis n p))
          (orthogonalFrame K) (orthogonalFrame K) A)
        (orthogonalTangentBasis A p)) = (((n : ℝ) - 2) / 4) * ‖K‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  calc
    _ = ∑ p : SkewOrthonormalBasis.UpperPair n,
        (1 / 4 : ℝ) *
          ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [orthogonalTangentBasis_apply, orthogonalCurvature_frame_metric]
      exact SkewFrobeniusConnectionAlgebra.quarter_commutator_energy
        (SkewOrthonormalBasis.basis n p) K
    _ = (1 / 4 : ℝ) * (∑ p : SkewOrthonormalBasis.UpperPair n,
        ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [SkewOrthonormalBasis.orthonormal_commutator_energy_sum K]; ring

/-- The scalar contraction of the projected curvature over these canonical extensions;
tensoriality is not built into this definition. -/
def orthogonalCurvatureContraction {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    ℝ := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact ∑ p : SkewOrthonormalBasis.UpperPair n,
    (orthogonalMetric n).inner A
      (orthogonalCurvature (orthogonalFrame (SkewOrthonormalBasis.basis n p))
        (orthogonalFrame (orthogonalTangentIsometry A v)) (orthogonalFrame (orthogonalTangentIsometry A v)) A)
      (orthogonalTangentBasis A p)

theorem orthogonalCurvatureContraction_eq {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    orthogonalCurvatureContraction A v = (((n : ℝ) - 2) / 4) * ‖v‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  unfold orthogonalCurvatureContraction
  rw [orthogonalCurvature_frame_contraction, (orthogonalTangentIsometry A).norm_map]


/-- Contract the projected curvature in the standard diagonal order over the
orthonormal tangent basis and the canonical fields. -/
theorem specialCurvature_frame_contraction {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (K : Skew n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    (∑ p : SkewOrthonormalBasis.UpperPair n,
      (specialMetric n).inner A
        (specialCurvature (specialFrame (SkewOrthonormalBasis.basis n p))
          (specialFrame K) (specialFrame K) A)
        (specialTangentBasis A p)) = (((n : ℝ) - 2) / 4) * ‖K‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  calc
    _ = ∑ p : SkewOrthonormalBasis.UpperPair n,
        (1 / 4 : ℝ) *
          ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [specialTangentBasis_apply, specialCurvature_frame_metric]
      exact SkewFrobeniusConnectionAlgebra.quarter_commutator_energy
        (SkewOrthonormalBasis.basis n p) K
    _ = (1 / 4 : ℝ) * (∑ p : SkewOrthonormalBasis.UpperPair n,
        ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [SkewOrthonormalBasis.orthonormal_commutator_energy_sum K]; ring

/-- The scalar contraction of the projected curvature over these canonical extensions;
tensoriality is not built into this definition. -/
def specialCurvatureContraction {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    ℝ := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact ∑ p : SkewOrthonormalBasis.UpperPair n,
    (specialMetric n).inner A
      (specialCurvature (specialFrame (SkewOrthonormalBasis.basis n p))
        (specialFrame (specialTangentIsometry A v)) (specialFrame (specialTangentIsometry A v)) A)
      (specialTangentBasis A p)

theorem specialCurvatureContraction_eq {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    specialCurvatureContraction A v = (((n : ℝ) - 2) / 4) * ‖v‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  unfold specialCurvatureContraction
  rw [specialCurvature_frame_contraction, (specialTangentIsometry A).norm_map]


end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalCurvatureContraction

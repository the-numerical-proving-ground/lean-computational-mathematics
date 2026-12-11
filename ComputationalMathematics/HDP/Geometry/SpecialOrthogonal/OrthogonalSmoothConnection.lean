import ComputationalMathematics.Analysis.Geometry.SmoothConnection
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeRegularity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusInducedMetric

/-!
# Smooth projected connections on the actual orthogonal groups

The bundled smooth-section operations are literally the existing projected
ambient derivatives on the chosen O and SO atlases. Their output regularity
and actual module/Leibniz laws construct genuine smooth-section connections.
Their torsion is the builtin manifold bracket, and compatibility is with the
actual induced Frobenius metrics. The results retain all natural dimensions,
including zero, and install no global chart or tangent norm instance.
This module does not assert locality, Levi-Civita uniqueness or curvature.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothConnection
open NumStability.Analysis.Geometry
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalProjectedDerivative
  OrthogonalProjectedDerivativeProperties OrthogonalProjectedDerivativeRegularity
  OrthogonalInvariantFrameRegularity OrthogonalSmoothGroup FrobeniusInducedMetric

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance skewManifoldOne {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    IsManifold (𝓘(ℝ, Skew n)) 1 M :=
  IsManifold.of_le (n := ∞) (show (1 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)
/-- The chosen charted-space structure on the orthogonal group, modelled on skew-symmetric
matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := orthogonalLieGroup n
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n

/-- Bundle the actual projected derivative, retaining its actual smooth section. -/
def orthogonalCovDeriv {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ) where
  toFun A := orthogonalProjectedDerivative V W A
  contMDiff_toFun := contMDiff_orthogonalProjectedDerivative V W V.contMDiff W.contMDiff

@[simp] theorem orthogonalCovDeriv_apply {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalCovDeriv V W A = orthogonalProjectedDerivative V W A := rfl

/-- A genuine smooth connection whose operation is the actual projected derivative. -/
def orthogonalConnection (n : ℕ) :
    letI := OrthogonalSmoothAtlas.chosenChartedSpace n
    SmoothConnection (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ) where
  covDeriv := orthogonalCovDeriv
  add_left U V W := by
    apply ContMDiffSection.ext
    intro A
    exact projectedDerivative_add_left (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective U V W A
  smul_left a V W := by
    apply ContMDiffSection.ext
    intro A
    exact projectedDerivative_smul_left (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective a V W A
  add_right V W Z := by
    apply ContMDiffSection.ext
    intro A
    have hW := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) W W.contMDiff
    have hZ := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) Z Z.contMDiff
    exact projectedDerivative_add_right (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective V W Z A
      ((hW A).mdifferentiableAt (by simp)) ((hZ A).mdifferentiableAt (by simp))
  leibniz a V W A := by
    have hW := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) W W.contMDiff
    exact projectedDerivative_leibniz (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
      (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective a V W A
      ((a.contMDiff A).mdifferentiableAt (by simp)) ((hW A).mdifferentiableAt (by simp))

/-- The same bundled operator has zero torsion relative to the actual builtin bracket. -/
theorem orthogonalConnection_torsion {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalConnection n).covDeriv V W A - (orthogonalConnection n).covDeriv W V A =
      VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A := by
  have hV := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (contMDiff_orthogonal_val n) V V.contMDiff
  have hW := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (contMDiff_orthogonal_val n) W W.contMDiff
  exact projectedDerivative_torsion (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
    (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective V W A
    ((V.contMDiff A).mdifferentiableAt (by simp)) ((W.contMDiff A).mdifferentiableAt (by simp))
    ((hV A).mdifferentiableAt (by simp)) ((hW A).mdifferentiableAt (by simp))

/-- The same actual smooth connection is compatible with the actual induced metric. -/
theorem orthogonalConnection_metric_compatible {n : ℕ}
    (V W Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
      (fun B => (orthogonalMetric n).inner B (W B) (Z B)) A (V A) =
      (orthogonalMetric n).inner A ((orthogonalConnection n).covDeriv V W A) (Z A) +
        (orthogonalMetric n).inner A (W A) ((orthogonalConnection n).covDeriv V Z A) := by
  have hW := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (contMDiff_orthogonal_val n) W W.contMDiff
  have hZ := ambientField_contMDiff (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (contMDiff_orthogonal_val n) Z Z.contMDiff
  exact projectedDerivative_metric_compatible (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
    (contMDiff_orthogonal_val n) (fun A => A.property) orthogonal_mfderiv_val_injective V W Z A
    ((hW A).mdifferentiableAt (by simp)) ((hZ A).mdifferentiableAt (by simp))

/-- Bundle the actual projected derivative, retaining its actual smooth section. -/
def specialCovDeriv {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n) where
  toFun A := specialProjectedDerivative V W A
  contMDiff_toFun := contMDiff_specialProjectedDerivative V W V.contMDiff W.contMDiff

@[simp] theorem specialCovDeriv_apply {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n) :
    specialCovDeriv V W A = specialProjectedDerivative V W A := rfl

/-- A genuine smooth connection whose operation is the actual projected derivative. -/
def specialConnection (n : ℕ) :
    letI := SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
    SmoothConnection (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n) where
  covDeriv := specialCovDeriv
  add_left U V W := by
    apply ContMDiffSection.ext
    intro A
    exact projectedDerivative_add_left (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective U V W A
  smul_left a V W := by
    apply ContMDiffSection.ext
    intro A
    exact projectedDerivative_smul_left (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective a V W A
  add_right V W Z := by
    apply ContMDiffSection.ext
    intro A
    have hW := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) W W.contMDiff
    have hZ := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) Z Z.contMDiff
    exact projectedDerivative_add_right (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective V W Z A
      ((hW A).mdifferentiableAt (by simp)) ((hZ A).mdifferentiableAt (by simp))
  leibniz a V W A := by
    have hW := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) W W.contMDiff
    exact projectedDerivative_leibniz (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
      (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective a V W A
      ((a.contMDiff A).mdifferentiableAt (by simp)) ((hW A).mdifferentiableAt (by simp))

/-- The same bundled operator has zero torsion relative to the actual builtin bracket. -/
theorem specialConnection_torsion {n : ℕ} (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n) :
    (specialConnection n).covDeriv V W A - (specialConnection n).covDeriv W V A =
      VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A := by
  have hV := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) (contMDiff_special_val n) V V.contMDiff
  have hW := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) (contMDiff_special_val n) W W.contMDiff
  exact projectedDerivative_torsion (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
    (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective V W A
    ((V.contMDiff A).mdifferentiableAt (by simp)) ((W.contMDiff A).mdifferentiableAt (by simp))
    ((hV A).mdifferentiableAt (by simp)) ((hW A).mdifferentiableAt (by simp))

/-- The same actual smooth connection is compatible with the actual induced metric. -/
theorem specialConnection_metric_compatible {n : ℕ}
    (V W Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n) :
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
      (fun B => (specialMetric n).inner B (W B) (Z B)) A (V A) =
      (specialMetric n).inner A ((specialConnection n).covDeriv V W A) (Z A) +
        (specialMetric n).inner A (W A) ((specialConnection n).covDeriv V Z A) := by
  have hW := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) (contMDiff_special_val n) W W.contMDiff
  have hZ := ambientField_contMDiff (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) (contMDiff_special_val n) Z Z.contMDiff
  exact projectedDerivative_metric_compatible (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n)
    (contMDiff_special_val n) (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective V W Z A
    ((hW A).mdifferentiableAt (by simp)) ((hZ A).mdifferentiableAt (by simp))

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothConnection

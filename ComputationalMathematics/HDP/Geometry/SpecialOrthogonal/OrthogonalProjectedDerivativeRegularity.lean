import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeProperties
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantFrameRegularity

/-!
# Smoothness of the actual projected ambient derivative

Actual tangent fields are recovered from their smooth ambient images through
the fixed skew orthogonal projection, the actual identity left readout, and
the builtin invariant frame. The projected derivative therefore maps smooth
tangent sections to smooth tangent sections on the chosen O and SO atlases,
in every natural dimension including zero. No moving chart derivative is
identified with a constant-space derivative, no identity inclusion derivative
is stipulated, and no tangent norm is replaced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeRegularity
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalLocalFiber
  OrthogonalTangentKernel OrthogonalSmoothInclusion OrthogonalProjectedDerivative
  OrthogonalTranslationDerivative OrthogonalSmoothGroup OrthogonalInvariantFrameRegularity

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) := Matrix.finiteDimensional

/-- A fixed continuous linear skew projection applied after actual transpose readout. -/
def skewAmbientReadout {n : ℕ} (A X : Mat n) : Skew n :=
  (skewAdjointMatricesSubmodule (1 : Mat n)).orthogonalProjectionOnto (A.transpose * X)

theorem skewAmbientReadout_val {n : ℕ} (A X : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hX : X ∈ (derivative A).ker) :
    (skewAmbientReadout A X).val = A.transpose * X := by
  change (skewAdjointMatricesSubmodule (1 : Mat n)).starProjection (A.transpose * X) = _
  apply Submodule.starProjection_eq_self_iff.mpr
  apply (mem_skew_iff _).mpr
  exact (canonical_skew_factor A hA X ((derivative_eq_zero_iff A X).mp hX)).1

theorem contMDiff_skewAmbientReadout {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Skew n) M]
    (j Y : M → Mat n)
    (hj : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ j)
    (hY : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ Y) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) ∞
      (fun A => skewAmbientReadout (j A) (Y A)) := by
  have ht := (OrthogonalConstraintCalculus.transposeCLM n).contDiff.comp_contMDiff hj
  exact (skewAdjointMatricesSubmodule (1 : Mat n)).orthogonalProjectionOnto.contDiff.comp_contMDiff
    (contMDiff_matrix_mul ht hY)

local instance skewManifoldOne {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    IsManifold (𝓘(ℝ, Skew n)) 1 M :=
  IsManifold.of_le (n := ∞) (show (1 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)

/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := orthogonalLieGroup n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n

/-- Recover a field by the actual fixed identity readout and the builtin frame. -/
def orthogonalAmbientLift {n : ℕ} (Y : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    TangentSpace (𝓘(ℝ, Skew n)) A :=
  mulInvariantVectorField
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm
      (skewAmbientReadout (A : Mat n) (Y A))) A

theorem orthogonalAmbientLift_image {n : ℕ} (Y : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
    (hY : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, Y A ∈ (derivative (A : Mat n)).ker) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDerivative A (orthogonalAmbientLift Y A) = Y A := by
  let K := skewAmbientReadout (A : Mat n) (Y A)
  have h1 : orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ)
      ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K) = K.val := by
    have hh := congrArg Subtype.val
      ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).apply_symm_apply K)
    rw [orthogonalLeftReadout_val] at hh
    change (1 : Mat n).transpose * orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ)
      ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K) = K.val at hh
    simpa only [Matrix.transpose_one, one_mul] using hh
  change orthogonalDerivative A (mulInvariantVectorField _ A) = Y A
  rw [orthogonalDerivative_mulInvariantVectorField, h1]
  rw [show K.val = (A : Mat n).transpose * Y A from
    skewAmbientReadout_val (A : Mat n) (Y A) (A.property) (hY A)]
  exact reconstruct_from_transpose_mul (A : Mat n) (A.property) (Y A)

theorem contMDiff_orthogonalAmbientLift {n : ℕ} (Y : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n)
    (hY : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ Y) :
    ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (orthogonalAmbientLift Y A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))) := by
  have hK := contMDiff_skewAmbientReadout
    (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) Y (contMDiff_orthogonal_val n) hY
  have hv := (orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm.contDiff.comp_contMDiff hK
  exact contMDiff_joint_mulInvariantVectorField.comp (contMDiff_id.prodMk hv)

/-- Actual output-field regularity, obtained from its polynomial ambient image. -/
theorem contMDiff_orthogonalProjectedDerivative {n : ℕ}
    (V W : (Matrix.orthogonalGroup (Fin n) ℝ) → Skew n)
    (hV : ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (V A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))))
    (hW : ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (W A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)))) :
    ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (orthogonalProjectedDerivative V W A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))) := by
  let j : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n := Subtype.val
  let Y : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n := fun A =>
    FrobeniusTangentProjection.projectionFormula (A : Mat n)
      (actualDerivative (ambientField j W) A (V A))
  have hD := ambientField_contMDiff (ambientField j W)
    (ambientField_contMDiff j (contMDiff_orthogonal_val n) W hW) V hV
  have hY : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ Y := by
    have h := (FrobeniusTangentProjection.contDiff_projectionFormula n).comp_contMDiff
      ((contMDiff_orthogonal_val n).prodMk_space hD)
    exact h
  have hIm : ∀ A, orthogonalDerivative A (orthogonalProjectedDerivative V W A) = Y A := by
    intro A
    exact projectedDerivative_image_formula j (contMDiff_orthogonal_val n)
      (fun A => A.property) orthogonal_mfderiv_val_injective V W A
  have hmem : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, Y A ∈ (derivative (A : Mat n)).ker := by
    intro A
    rw [← hIm A]
    exact orthogonalDerivative_mem_kernel A _
  have heq : (fun A => orthogonalProjectedDerivative V W A) = orthogonalAmbientLift Y := by
    funext A
    apply orthogonal_mfderiv_val_injective A
    exact (hIm A).trans (orthogonalAmbientLift_image Y hmem A).symm
  have hsection : (fun A => (Bundle.TotalSpace.mk' (Skew n) A
      (orthogonalProjectedDerivative V W A) : TangentBundle (𝓘(ℝ, Skew n)) _)) =
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A
        (orthogonalAmbientLift Y A) : TangentBundle (𝓘(ℝ, Skew n)) _)) := by
    funext A
    rw [congrFun heq A]
  rw [hsection]
  exact contMDiff_orthogonalAmbientLift Y hY

/-- Recover a field by the actual fixed identity readout and the builtin frame. -/
def specialAmbientLift {n : ℕ} (Y : (Frobenius.SpecialOrthogonal n) → Mat n) (A : Frobenius.SpecialOrthogonal n) :
    TangentSpace (𝓘(ℝ, Skew n)) A :=
  mulInvariantVectorField
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm
      (skewAmbientReadout (A : Mat n) (Y A))) A

theorem specialAmbientLift_image {n : ℕ} (Y : (Frobenius.SpecialOrthogonal n) → Mat n)
    (hY : ∀ A : Frobenius.SpecialOrthogonal n, Y A ∈ (derivative (A : Mat n)).ker) (A : Frobenius.SpecialOrthogonal n) :
    specialDerivative A (specialAmbientLift Y A) = Y A := by
  let K := skewAmbientReadout (A : Mat n) (Y A)
  have h1 : specialDerivative (1 : Frobenius.SpecialOrthogonal n)
      ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K) = K.val := by
    have hh := congrArg Subtype.val
      ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).apply_symm_apply K)
    rw [specialLeftReadout_val] at hh
    change (1 : Mat n).transpose * specialDerivative (1 : Frobenius.SpecialOrthogonal n)
      ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K) = K.val at hh
    simpa only [Matrix.transpose_one, one_mul] using hh
  change specialDerivative A (mulInvariantVectorField _ A) = Y A
  rw [specialDerivative_mulInvariantVectorField, h1]
  rw [show K.val = (A : Mat n).transpose * Y A from
    skewAmbientReadout_val (A : Mat n) (Y A) ((Frobenius.toO n A).property) (hY A)]
  exact reconstruct_from_transpose_mul (A : Mat n) ((Frobenius.toO n A).property) (Y A)

theorem contMDiff_specialAmbientLift {n : ℕ} (Y : (Frobenius.SpecialOrthogonal n) → Mat n)
    (hY : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ Y) :
    ContMDiff (M := Frobenius.SpecialOrthogonal n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (specialAmbientLift Y A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))) := by
  have hK := contMDiff_skewAmbientReadout
    (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) Y (contMDiff_special_val n) hY
  have hv := (specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm.contDiff.comp_contMDiff hK
  exact contMDiff_joint_mulInvariantVectorField.comp (contMDiff_id.prodMk hv)

/-- Actual output-field regularity, obtained from its polynomial ambient image. -/
theorem contMDiff_specialProjectedDerivative {n : ℕ}
    (V W : (Frobenius.SpecialOrthogonal n) → Skew n)
    (hV : ContMDiff (M := Frobenius.SpecialOrthogonal n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (V A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))))
    (hW : ContMDiff (M := Frobenius.SpecialOrthogonal n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (W A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)))) :
    ContMDiff (M := Frobenius.SpecialOrthogonal n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A (specialProjectedDerivative V W A) :
        TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))) := by
  let j : (Frobenius.SpecialOrthogonal n) → Mat n := Subtype.val
  let Y : (Frobenius.SpecialOrthogonal n) → Mat n := fun A =>
    FrobeniusTangentProjection.projectionFormula (A : Mat n)
      (actualDerivative (ambientField j W) A (V A))
  have hD := ambientField_contMDiff (ambientField j W)
    (ambientField_contMDiff j (contMDiff_special_val n) W hW) V hV
  have hY : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ Y := by
    have h := (FrobeniusTangentProjection.contDiff_projectionFormula n).comp_contMDiff
      ((contMDiff_special_val n).prodMk_space hD)
    exact h
  have hIm : ∀ A, specialDerivative A (specialProjectedDerivative V W A) = Y A := by
    intro A
    exact projectedDerivative_image_formula j (contMDiff_special_val n)
      (fun A => (Frobenius.toO n A).property) special_mfderiv_val_injective V W A
  have hmem : ∀ A : Frobenius.SpecialOrthogonal n, Y A ∈ (derivative (A : Mat n)).ker := by
    intro A
    rw [← hIm A]
    exact specialDerivative_mem_kernel A _
  have heq : (fun A => specialProjectedDerivative V W A) = specialAmbientLift Y := by
    funext A
    apply special_mfderiv_val_injective A
    exact (hIm A).trans (specialAmbientLift_image Y hmem A).symm
  have hsection : (fun A => (Bundle.TotalSpace.mk' (Skew n) A
      (specialProjectedDerivative V W A) : TangentBundle (𝓘(ℝ, Skew n)) _)) =
      (fun A => (Bundle.TotalSpace.mk' (Skew n) A
        (specialAmbientLift Y A) : TangentBundle (𝓘(ℝ, Skew n)) _)) := by
    funext A
    rw [congrFun heq A]
  rw [hsection]
  exact contMDiff_specialAmbientLift Y hY

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeRegularity

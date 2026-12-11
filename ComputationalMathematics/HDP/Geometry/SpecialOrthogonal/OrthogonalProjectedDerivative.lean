import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentKernel
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentProjection

/-!
# Actual orthogonal projection of ambient field derivatives

Differentiate the actual ambient image of a
tangent field, project by the canonical orthogonal projection onto the actual
constraint kernel, and return through the actual inclusion-derivative kernel
equivalence. No half-commutator or connection is postulated. This initial core
proves the literal inclusion image, first-slot linearity and second-slot
additivity under genuine ambient-image differentiability hypotheses. Leibniz, torsion and metric compatibility remain separate subsequent
obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivative
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalLocalFiber
  OrthogonalTangentKernel OrthogonalSmoothInclusion

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices `Mat n`. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Skew n) M]

/-- The actual ambient inclusion image of a tangent field. TangentSpace of the
self model has its existing underlying Skew type; no fiber norm is added. -/
def ambientField (f : M → Mat n) (W : M → Skew n) : M → Mat n :=
  fun A => actualDerivative f A (W A)

theorem ambientField_add (f : M → Mat n) (W Z : M → Skew n) :
    ambientField f (fun A => W A + Z A) = ambientField f W + ambientField f Z := by
  funext A
  exact map_add (actualDerivative f A) (W A) (Z A)

theorem ambientField_smul (f : M → Mat n) (a : M → ℝ) (W : M → Skew n) :
    ambientField f (fun A => a A • W A) = fun A => a A • ambientField f W A := by
  funext A
  exact map_smul (actualDerivative f A) (a A) (W A)

/-- Lift the canonical ambient kernel projection through the very actual
inclusion derivative equivalence. -/
def projectedLift (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A)) (A : M) :
    Mat n →L[ℝ] Skew n :=
  (kernelDerivativeEquiv f hf horth A (hinj A)).symm.toContinuousLinearMap.comp
    (derivative (f A)).ker.orthogonalProjectionOnto

theorem actualDerivative_projectedLift (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A)) (A : M) (X : Mat n) :
    actualDerivative f A (projectedLift f hf horth hinj A X) =
      (derivative (f A)).ker.starProjection X := by
  have hh := congrArg Subtype.val
    ((kernelDerivativeEquiv f hf horth A (hinj A)).apply_symm_apply
      ((derivative (f A)).ker.orthogonalProjectionOnto X))
  simpa only [kernelDerivativeEquiv_apply, kernelDerivative_val,
    Submodule.coe_orthogonalProjectionOnto_apply] using! hh

theorem projectedLift_actualDerivative (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A)) (A : M) (v : Skew n) :
    projectedLift f hf horth hinj A (actualDerivative f A v) = v := by
  apply hinj A
  rw [actualDerivative_projectedLift]
  exact Submodule.starProjection_eq_self_iff.mpr
    (actualDerivative_mem_kernel f hf horth A v)

/-- The actual projected ambient derivative, valued in the actual tangent
space at A. The construction uses only the retained actual differential. -/
def projectedDerivative (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (V W : M → Skew n) (A : M) : TangentSpace (𝓘(ℝ, Skew n)) A :=
  projectedLift f hf horth hinj A (actualDerivative (ambientField f W) A (V A))

theorem projectedDerivative_image (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A)) (V W : M → Skew n) (A : M) :
    actualDerivative f A (projectedDerivative f hf horth hinj V W A) =
      (derivative (f A)).ker.starProjection (actualDerivative (ambientField f W) A (V A)) :=
  actualDerivative_projectedLift f hf horth hinj A _

theorem projectedDerivative_image_formula (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A)) (V W : M → Skew n) (A : M) :
    actualDerivative f A (projectedDerivative f hf horth hinj V W A) =
      FrobeniusTangentProjection.projectionFormula (f A)
        (actualDerivative (ambientField f W) A (V A)) := by
  rw [projectedDerivative_image,
    FrobeniusTangentProjection.kernel_starProjection_apply (f A) (horth A)]

theorem projectedDerivative_add_left (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (U V W : M → Skew n) (A : M) :
    projectedDerivative f hf horth hinj (fun B => U B + V B) W A =
      projectedDerivative f hf horth hinj U W A + projectedDerivative f hf horth hinj V W A := by
  simp only [projectedDerivative, map_add]

theorem projectedDerivative_smul_left (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (a : M → ℝ) (V W : M → Skew n) (A : M) :
    projectedDerivative f hf horth hinj (fun B => a B • V B) W A =
      a A • projectedDerivative f hf horth hinj V W A := by
  simp only [projectedDerivative, map_smul]

theorem projectedDerivative_add_right (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (V W Z : M → Skew n) (A : M)
    (hW : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f W) A)
    (hZ : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f Z) A) :
    projectedDerivative f hf horth hinj V (fun B => W B + Z B) A =
      projectedDerivative f hf horth hinj V W A + projectedDerivative f hf horth hinj V Z A := by
  have hd : actualDerivative (ambientField f W + ambientField f Z) A =
      actualDerivative (ambientField f W) A + actualDerivative (ambientField f Z) A :=
    mfderiv_add hW hZ
  simp only [projectedDerivative, ambientField_add, hd, add_apply, map_add]

end Generic

/-- The smooth atlas of the orthogonal group, with charts valued in `Skew n`. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n

/-- The construction on the actual orthogonal carrier in its named atlas. -/
def orthogonalProjectedDerivative {n : ℕ}
    (V W : Matrix.orthogonalGroup (Fin n) ℝ → Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : TangentSpace (𝓘(ℝ, Skew n)) A :=
  projectedDerivative (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n)
    (contMDiff_orthogonal_val n) (fun B => B.property)
    orthogonal_mfderiv_val_injective V W A

/-- The same construction on the existing actual special orthogonal carrier. -/
def specialProjectedDerivative {n : ℕ} (V W : Frobenius.SpecialOrthogonal n → Skew n)
    (A : Frobenius.SpecialOrthogonal n) : TangentSpace (𝓘(ℝ, Skew n)) A :=
  projectedDerivative (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n)
    (contMDiff_special_val n) (fun B => (Frobenius.toO n B).property)
    special_mfderiv_val_injective V W A

theorem orthogonalProjectedDerivative_image {n : ℕ}
    (V W : Matrix.orthogonalGroup (Fin n) ℝ → Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDerivative A (orthogonalProjectedDerivative V W A) =
      (derivative (A : Mat n)).ker.starProjection
        (actualDerivative (ambientField
          (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) W) A (V A)) :=
  projectedDerivative_image _ (contMDiff_orthogonal_val n) (fun B => B.property)
    orthogonal_mfderiv_val_injective V W A

theorem specialProjectedDerivative_image {n : ℕ}
    (V W : Frobenius.SpecialOrthogonal n → Skew n) (A : Frobenius.SpecialOrthogonal n) :
    specialDerivative A (specialProjectedDerivative V W A) =
      (derivative A.val).ker.starProjection
        (actualDerivative (ambientField
          (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) W) A (V A)) :=
  projectedDerivative_image _ (contMDiff_special_val n)
    (fun B => (Frobenius.toO n B).property) special_mfderiv_val_injective V W A

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivative

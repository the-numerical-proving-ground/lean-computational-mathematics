import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalConnectionUniqueness
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalCanonicalCurvatureTrace
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Scalar calculus in the actual normalized orthogonal frame

Directional action is the actual scalar manifold derivative along the existing
canonical invariant frame. It preserves genuine bundled smooth real functions,
is real linear and satisfies product Leibniz. The builtin frame bracket and
the exact derivative commutator are identified through actual inclusion images
and the true manifold bracket chain identity, using the existing explicit skew
commutator subtype without installing a new bracket instance.
The normalized-basis sum of squares is defined as a frame operator. A
Laplace-Beltrami identification is a separate mathematical obligation.
All statements retain the chosen O and SO atlases in every natural dimension.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameScalarCalculus
open NumStability.Analysis.Geometry
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothGroup OrthogonalSmoothInclusion OrthogonalConnectionUniqueness
  OrthogonalInvariantFrameRegularity OrthogonalTangentFrame OrthogonalLieBracket
  OrthogonalCanonicalCurvatureTrace

section Scalar
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Apply the actual scalar derivative to a genuine smooth tangent section. -/
def scalarDirectional (V : SmoothTangentField (𝓘(ℝ, E)) M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞ :=
  ⟨fun A => (modelDerivative (E := E) (F := ℝ) f A) (V A),
    contMDiff_mfderiv_apply_field f f.contMDiff V V.contMDiff⟩

@[simp] theorem scalarDirectional_apply (V : SmoothTangentField (𝓘(ℝ, E)) M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (A : M) :
    scalarDirectional V f A = (modelDerivative (E := E) (F := ℝ) f A) (V A) := rfl

theorem scalarDirectional_add (V : SmoothTangentField (𝓘(ℝ, E)) M)
    (f g : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    scalarDirectional V (f + g) = scalarDirectional V f + scalarDirectional V g := by
  apply ContMDiffMap.ext
  intro A
  have hd := mfderiv_add ((f.contMDiff A).mdifferentiableAt (by simp))
    ((g.contMDiff A).mdifferentiableAt (by simp))
  have heval := congrArg (fun L : E →L[ℝ] ℝ => L (V A)) hd
  simpa only [scalarDirectional, ContMDiffMap.coeFn_mk, ContMDiffMap.coe_add,
    Pi.add_apply, modelDerivative, add_apply] using heval

theorem scalarDirectional_smul (V : SmoothTangentField (𝓘(ℝ, E)) M)
    (c : ℝ) (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    scalarDirectional V (c • f) = c • scalarDirectional V f := by
  apply ContMDiffMap.ext
  intro A
  have hd := (((f.contMDiff A).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c).mfderiv
  have heval := congrArg (fun L : E →L[ℝ] ℝ => L (V A)) hd
  simpa only [scalarDirectional, ContMDiffMap.coeFn_mk, ContMDiffMap.coe_smul,
    Pi.smul_apply, modelDerivative, smul_apply] using heval

theorem scalarDirectional_mul (V : SmoothTangentField (𝓘(ℝ, E)) M)
    (f g : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    scalarDirectional V (f * g) = f * scalarDirectional V g + scalarDirectional V f * g := by
  apply ContMDiffMap.ext
  intro A
  have hd := (((f.contMDiff A).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    ((g.contMDiff A).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have heval := congrArg (fun L : E →L[ℝ] ℝ => L (V A)) hd
  change (modelDerivative (E := E) (F := ℝ) (fun B => f B * g B) A) (V A) =
    f A * (modelDerivative (E := E) (F := ℝ) g A) (V A) +
      g A * (modelDerivative (E := E) (F := ℝ) f A) (V A) at heval
  change (modelDerivative (E := E) (F := ℝ) (fun B => f B * g B) A) (V A) =
    f A * (modelDerivative (E := E) (F := ℝ) g A) (V A) +
      (modelDerivative (E := E) (F := ℝ) f A) (V A) * g A
  simpa only [mul_comm] using heval

/-- The genuine builtin bracket controls commutation of actual scalar derivatives. -/
theorem scalarDirectional_commutator_at [CompleteSpace E]
    (U V : SmoothTangentField (𝓘(ℝ, E)) M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (A : M) :
    scalarDirectional U (scalarDirectional V f) A -
        scalarDirectional V (scalarDirectional U f) A =
      (modelDerivative (E := E) (F := ℝ) f A)
        (VectorField.mlieBracket (𝓘(ℝ, E)) U V A) := by
  have hDU := contMDiff_mfderiv_apply_field f f.contMDiff U U.contMDiff
  have hDV := contMDiff_mfderiv_apply_field f f.contMDiff V V.contMDiff
  exact (mfderiv_apply_mlieBracket f f.contMDiff U V A
    ((U.contMDiff A).mdifferentiableAt (by simp)) ((V.contMDiff A).mdifferentiableAt (by simp))
    ((hDU A).mdifferentiableAt (by simp)) ((hDV A).mdifferentiableAt (by simp))).symm
end Scalar

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices `Mat n`. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance skewComplete (n : ℕ) : CompleteSpace (Skew n) := FiniteDimensional.completeSpace ℝ (Skew n)
/-- The smooth atlas of the orthogonal group, with charts valued in `Skew n`. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.isManifold n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := orthogonalLieGroup n
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n
local instance skewSourceOne {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    IsManifold (𝓘(ℝ, Skew n)) 1 M :=
  IsManifold.of_le (n := ∞) (show (1 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)

/-- Actual scalar derivative in the canonical invariant frame direction K. -/
def orthogonalFrameDeriv {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ :=
  scalarDirectional (orthogonalSmoothFrame K) f

@[simp] theorem orthogonalFrameDeriv_apply {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalFrameDeriv K f A =
      (modelDerivative (E := Skew n) (F := ℝ) f A) (orthogonalFrame K A) := rfl

theorem orthogonalFrameDeriv_contMDiff {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    ContMDiff (𝓘(ℝ, Skew n)) 𝓘(ℝ) ∞ (orthogonalFrameDeriv K f) :=
  (orthogonalFrameDeriv K f).contMDiff

theorem orthogonalFrameDeriv_add {n : ℕ} (K : Skew n) (f g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv K (f + g) = orthogonalFrameDeriv K f + orthogonalFrameDeriv K g :=
  scalarDirectional_add (orthogonalSmoothFrame K) f g

theorem orthogonalFrameDeriv_smul {n : ℕ} (K : Skew n) (c : ℝ) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv K (c • f) = c • orthogonalFrameDeriv K f :=
  scalarDirectional_smul (orthogonalSmoothFrame K) c f

theorem orthogonalFrameDeriv_mul {n : ℕ} (K : Skew n) (f g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv K (f * g) = f * orthogonalFrameDeriv K g + orthogonalFrameDeriv K f * g :=
  scalarDirectional_mul (orthogonalSmoothFrame K) f g

/-- Actual builtin frame bracket, identified by its genuine matrix inclusion
image. The skew commutator is the existing explicit bilinear subtype map. -/
theorem orthogonalFrame_mlieBracket {n : ℕ} (K L : Skew n) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    VectorField.mlieBracket (𝓘(ℝ, Skew n)) (orthogonalFrame K) (orthogonalFrame L) A =
      orthogonalFrame (skewCommutatorBilinear n K L) A := by
  have hh := mfderiv_mlieBracket_of_matrix_images
    (Subtype.val : (Matrix.orthogonalGroup (Fin n) ℝ) → Mat n) (contMDiff_orthogonal_val n)
    (orthogonalFrame K) (orthogonalFrame L) A
    (((orthogonalSmoothFrame K).contMDiff A).mdifferentiableAt (by simp))
    (((orthogonalSmoothFrame L).contMDiff A).mdifferentiableAt (by simp))
    K.val L.val (fun B => orthogonalFrame_image K B) (fun B => orthogonalFrame_image L B)
  apply orthogonal_mfderiv_val_injective A
  change orthogonalDerivative A (VectorField.mlieBracket (𝓘(ℝ, Skew n)) (orthogonalFrame K) (orthogonalFrame L) A) =
    orthogonalDerivative A (orthogonalFrame (skewCommutatorBilinear n K L) A)
  rw [orthogonalFrame_image, skewCommutatorBilinear_val]
  calc
    _ = ((A : Mat n) * K.val) * L.val - ((A : Mat n) * L.val) * K.val := hh
    _ = (A : Mat n) * SkewCommutatorEnergy.commutator K.val L.val := by
      simp only [SkewCommutatorEnergy.commutator, Matrix.mul_sub, Matrix.mul_assoc]

/-- Exact commutation of actual scalar frame derivatives, with no replacement
Lie bracket or identity-chart normalization. -/
theorem orthogonalFrameDeriv_commutator {n : ℕ} (K L : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv K (orthogonalFrameDeriv L f) - orthogonalFrameDeriv L (orthogonalFrameDeriv K f) =
      orthogonalFrameDeriv (skewCommutatorBilinear n K L) f := by
  apply ContMDiffMap.ext
  intro A
  exact (scalarDirectional_commutator_at (orthogonalSmoothFrame K) (orthogonalSmoothFrame L) f A).trans
    (congrArg (modelDerivative (E := Skew n) (F := ℝ) f A) (orthogonalFrame_mlieBracket K L A))

/-- Sum of squares in the existing normalized Frobenius frame basis. This is
a frame operator; no Laplace-Beltrami identification is part of its definition. -/
def orthogonalFrameSumSquares {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ :=
  ∑ p : SkewOrthonormalBasis.UpperPair n,
    orthogonalFrameDeriv (SkewOrthonormalBasis.basis n p)
      (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n p) f)

/-- Actual scalar derivative in the canonical invariant frame direction K. -/
def specialFrameDeriv {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ :=
  scalarDirectional (specialSmoothFrame K) f

@[simp] theorem specialFrameDeriv_apply {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) (A : Frobenius.SpecialOrthogonal n) :
    specialFrameDeriv K f A =
      (modelDerivative (E := Skew n) (F := ℝ) f A) (specialFrame K A) := rfl

theorem specialFrameDeriv_contMDiff {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    ContMDiff (𝓘(ℝ, Skew n)) 𝓘(ℝ) ∞ (specialFrameDeriv K f) :=
  (specialFrameDeriv K f).contMDiff

theorem specialFrameDeriv_add {n : ℕ} (K : Skew n) (f g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv K (f + g) = specialFrameDeriv K f + specialFrameDeriv K g :=
  scalarDirectional_add (specialSmoothFrame K) f g

theorem specialFrameDeriv_smul {n : ℕ} (K : Skew n) (c : ℝ) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv K (c • f) = c • specialFrameDeriv K f :=
  scalarDirectional_smul (specialSmoothFrame K) c f

theorem specialFrameDeriv_mul {n : ℕ} (K : Skew n) (f g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv K (f * g) = f * specialFrameDeriv K g + specialFrameDeriv K f * g :=
  scalarDirectional_mul (specialSmoothFrame K) f g

/-- Actual builtin frame bracket, identified by its genuine matrix inclusion
image. The skew commutator is the existing explicit bilinear subtype map. -/
theorem specialFrame_mlieBracket {n : ℕ} (K L : Skew n) (A : Frobenius.SpecialOrthogonal n) :
    VectorField.mlieBracket (𝓘(ℝ, Skew n)) (specialFrame K) (specialFrame L) A =
      specialFrame (skewCommutatorBilinear n K L) A := by
  have hh := mfderiv_mlieBracket_of_matrix_images
    (Subtype.val : (Frobenius.SpecialOrthogonal n) → Mat n) (contMDiff_special_val n)
    (specialFrame K) (specialFrame L) A
    (((specialSmoothFrame K).contMDiff A).mdifferentiableAt (by simp))
    (((specialSmoothFrame L).contMDiff A).mdifferentiableAt (by simp))
    K.val L.val (fun B => specialFrame_image K B) (fun B => specialFrame_image L B)
  apply special_mfderiv_val_injective A
  change specialDerivative A (VectorField.mlieBracket (𝓘(ℝ, Skew n)) (specialFrame K) (specialFrame L) A) =
    specialDerivative A (specialFrame (skewCommutatorBilinear n K L) A)
  rw [specialFrame_image, skewCommutatorBilinear_val]
  calc
    _ = ((A : Mat n) * K.val) * L.val - ((A : Mat n) * L.val) * K.val := hh
    _ = (A : Mat n) * SkewCommutatorEnergy.commutator K.val L.val := by
      simp only [SkewCommutatorEnergy.commutator, Matrix.mul_sub, Matrix.mul_assoc]

/-- Exact commutation of actual scalar frame derivatives, with no replacement
Lie bracket or identity-chart normalization. -/
theorem specialFrameDeriv_commutator {n : ℕ} (K L : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv K (specialFrameDeriv L f) - specialFrameDeriv L (specialFrameDeriv K f) =
      specialFrameDeriv (skewCommutatorBilinear n K L) f := by
  apply ContMDiffMap.ext
  intro A
  exact (scalarDirectional_commutator_at (specialSmoothFrame K) (specialSmoothFrame L) f A).trans
    (congrArg (modelDerivative (E := Skew n) (F := ℝ) f A) (specialFrame_mlieBracket K L A))

/-- Sum of squares in the existing normalized Frobenius frame basis. This is
a frame operator; no Laplace-Beltrami identification is part of its definition. -/
def specialFrameSumSquares {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ :=
  ∑ p : SkewOrthonormalBasis.UpperPair n,
    specialFrameDeriv (SkewOrthonormalBasis.basis n p)
      (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameScalarCalculus

import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivative
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLieBracket
import ComputationalMathematics.Analysis.Geometry.ImmersionMetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Laws of the actual orthogonally projected ambient derivative

The projected derivative satisfies Leibniz, builtin manifold-bracket torsion,
and compatibility with the actual immersion-induced Frobenius metric.
These follow from actual scalar and inner-product product rules, the checked
bracket chain identity, and residual orthogonality of the canonical projection.
The hypotheses require genuine differentiability of actual ambient field
images and, for torsion, actual tangent-bundle sections. The results hold for
all natural dimensions, including zero. No tangent norm is replaced.
Output-field regularity and a packaged connection are separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeProperties
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalLocalFiber
  OrthogonalTangentKernel OrthogonalProjectedDerivative
open NumStability.Analysis.Geometry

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Skew n) M]

-- Reuse the canonical C¹ tangent topology explicitly; no tangent norm is added.
local instance manifoldOne [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    IsManifold (𝓘(ℝ, Skew n)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of `M` given by its tangent bundle core. -/
local instance tangentTopology [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) M) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) M).toTopologicalSpace

/-- An actual scalar/vector manifold product rule, obtained by composing the
ordinary scalar multiplication derivative with the actual product map. -/
theorem actualDerivative_smul_apply (a : M → ℝ) (P : M → Mat n) (A : M) (v : Skew n)
    (ha : MDifferentiableAt (𝓘(ℝ, Skew n)) 𝓘(ℝ) a A)
    (hP : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) P A) :
    actualDerivative (fun B => a B • P B) A v =
      a A • actualDerivative P A v +
        OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ) a A v • P A := by
  let : ChartedSpace (ℝ × Mat n) (ℝ × Mat n) := chartedSpaceSelf _
  let p : ℝ × Mat n := (a A, P A)
  have hp := ha.hasMFDerivAt.prodMk hP.hasMFDerivAt
  have hm := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hmM := hm.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hmM
  have hc := hmM.comp A hp
  have heval := congrArg (fun L : Skew n →L[ℝ] Mat n => L v) hc.mfderiv
  simpa [actualDerivative, OrthogonalLieBracket.modelDerivative, p] using! heval

theorem projectedDerivative_leibniz (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (a : M → ℝ) (V W : M → Skew n) (A : M)
    (ha : MDifferentiableAt (𝓘(ℝ, Skew n)) 𝓘(ℝ) a A)
    (hW : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f W) A) :
    projectedDerivative f hf horth hinj V (fun B => a B • W B) A =
      a A • projectedDerivative f hf horth hinj V W A +
        OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ) a A (V A) • (show TangentSpace (𝓘(ℝ, Skew n)) A from W A) := by
  simp only [projectedDerivative, ambientField_smul]
  rw [actualDerivative_smul_apply a (ambientField f W) A (V A) ha hW,
    map_add, map_smul, map_smul]
  simp only [ambientField, projectedLift_actualDerivative]

/-- A genuine inner-product manifold product rule, with the ambient matrix
inner-product dictionary explicitly fixed. -/
theorem modelDerivative_inner_apply (P Q : M → Mat n) (A : M) (v : Skew n)
    (hP : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) P A)
    (hQ : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) Q A) :
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
        (fun B => @inner ℝ (Mat n) _ (P B) (Q B)) A v =
      @inner ℝ (Mat n) _ (P A) (actualDerivative Q A v) +
        @inner ℝ (Mat n) _ (actualDerivative P A v) (Q A) := by
  let : ChartedSpace (Mat n × Mat n) (Mat n × Mat n) := chartedSpaceSelf _
  let p : Mat n × Mat n := (P A, Q A)
  have hp := hP.hasMFDerivAt.prodMk hQ.hasMFDerivAt
  have hm := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hmM := hm.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hmM
  have hc := hmM.comp A hp
  have heval := congrArg (fun L : Skew n →L[ℝ] ℝ => L v) hc.mfderiv
  simpa [actualDerivative, OrthogonalLieBracket.modelDerivative, p] using! heval

/-- Orthogonal projection retains all inner products against actual tangent
images. This is residual orthogonality, not an assumed metric identity. -/
theorem projectedLift_inner_right (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (A : M) (X : Mat n) (v : Skew n) :
    @inner ℝ (Mat n) _ (actualDerivative f A (projectedLift f hf horth hinj A X))
        (actualDerivative f A v) = @inner ℝ (Mat n) _ X (actualDerivative f A v) := by
  rw [actualDerivative_projectedLift]
  have hres := Submodule.starProjection_inner_eq_zero (K := (derivative (f A)).ker)
    X (actualDerivative f A v) (actualDerivative_mem_kernel f hf horth A v)
  rw [inner_sub_left] at hres
  exact (sub_eq_zero.mp hres).symm

theorem projectedLift_inner_left (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (A : M) (v : Skew n) (X : Mat n) :
    @inner ℝ (Mat n) _ (actualDerivative f A v)
        (actualDerivative f A (projectedLift f hf horth hinj A X)) =
      @inner ℝ (Mat n) _ (actualDerivative f A v) X := by
  rw [real_inner_comm, projectedLift_inner_right, real_inner_comm]

/-- Compatibility with the actual induced metric follows from the ordinary
ambient product rule and canonical projection residual orthogonality. -/
theorem projectedDerivative_metric_compatible [IsManifold (𝓘(ℝ, Skew n)) ∞ M]
    (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (V W Z : M → Skew n) (A : M)
    (hW : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f W) A)
    (hZ : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f Z) A) :
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
        (fun B => (ImmersionMetric.inducedMetric (I := 𝓘(ℝ, Skew n)) (E := Skew n) (V := Mat n) f hf hinj).inner B (W B) (Z B)) A (V A) =
      (ImmersionMetric.inducedMetric (I := 𝓘(ℝ, Skew n)) (E := Skew n) (V := Mat n) f hf hinj).inner A
          (projectedDerivative f hf horth hinj V W A) (Z A) +
        (ImmersionMetric.inducedMetric (I := 𝓘(ℝ, Skew n)) (E := Skew n) (V := Mat n) f hf hinj).inner A
          (W A) (projectedDerivative f hf horth hinj V Z A) := by
  change OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
      (fun B => @inner ℝ (Mat n) _ (ambientField f W B) (ambientField f Z B)) A (V A) =
    @inner ℝ (Mat n) _ (actualDerivative f A (projectedDerivative f hf horth hinj V W A))
        (actualDerivative f A (Z A)) +
      @inner ℝ (Mat n) _ (actualDerivative f A (W A))
        (actualDerivative f A (projectedDerivative f hf horth hinj V Z A))
  simp only [projectedDerivative]
  rw [projectedLift_inner_right, projectedLift_inner_left]
  have hh := modelDerivative_inner_apply (ambientField f W) (ambientField f Z) A (V A) hW hZ
  simpa only [ambientField, add_comm] using hh

/-- The torsion is the actual builtin manifold bracket. Its ambient chain
identity is the checked C² theorem, and the result is fixed by projection
because it is itself an actual inclusion-derivative image. -/
theorem projectedDerivative_torsion [IsManifold (𝓘(ℝ, Skew n)) ∞ M]
    (f : M → Mat n)
    (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (horth : ∀ A, f A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hinj : ∀ A, Function.Injective (actualDerivative f A))
    (V W : M → Skew n) (A : M)
    (hV : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent
      (fun B => (Bundle.TotalSpace.mk' (Skew n) B (V B) : TangentBundle (𝓘(ℝ, Skew n)) M)) A)
    (hW : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent
      (fun B => (Bundle.TotalSpace.mk' (Skew n) B (W B) : TangentBundle (𝓘(ℝ, Skew n)) M)) A)
    (hDV : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f V) A)
    (hDW : MDifferentiableAt (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) (ambientField f W) A) :
    projectedDerivative f hf horth hinj V W A - projectedDerivative f hf horth hinj W V A =
      VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A := by
  let : CompleteSpace (Skew n) := FiniteDimensional.completeSpace ℝ (Skew n)
  have hb : actualDerivative f A (VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A) =
      actualDerivative (ambientField f W) A (V A) -
        actualDerivative (ambientField f V) A (W A) :=
    OrthogonalLieBracket.mfderiv_apply_mlieBracket f hf V W A hV hW hDV hDW
  apply hinj A
  rw [map_sub, projectedDerivative_image, projectedDerivative_image,
    ← map_sub ((derivative (f A)).ker.starProjection), ← hb]
  exact Submodule.starProjection_eq_self_iff.mpr
    (actualDerivative_mem_kernel f hf horth A _)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivativeProperties

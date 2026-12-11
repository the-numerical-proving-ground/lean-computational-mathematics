import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothGroup
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalProjectedDerivative
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Smooth builtin invariant frames and ambient field images

The joint frame is the actual builtin
`mulInvariantVectorField`, with its input at the actual identity. Its joint
smoothness is proved through the actual multiplication tangent map and the
smooth inclusion of the fixed fiber at one. Smooth ambient images are obtained
by composing actual tangent maps and the canonical second projection of the
tangent bundle of a model space. No moving tangent derivative is declared
smooth as an untransported constant-space map, and no tangent norm is installed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Function
open scoped Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantFrameRegularity

open OrthogonalLinearization OrthogonalFixedSkew OrthogonalSmoothInclusion OrthogonalSmoothGroup

section TangentImages

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The actual inclusion of a fixed tangent fiber is smooth in its existing
underlying model. This does not add a norm instance to the tangent fiber. -/
theorem contMDiff_const_tangentFiber (x : M) :
    ContMDiff (𝓘(ℝ, E)) I.tangent ∞
      (fun v : E => (TotalSpace.mk' E x v : TangentBundle I M)) := by
  intro v
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_const, ?_⟩
  convert (contMDiffAt_id : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fun w : E => w) v)
    using 1
  ext w
  change tangentCoordChange I x x x w = w
  exact tangentCoordChange_self (mem_extChartAt_source x)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Apply the actual derivative of a smooth map to an actual smooth tangent
section. The actual tangent map carries the moving-fiber coordinates. -/
theorem contMDiff_mfderiv_apply_field
    (f : M → V) (hf : ContMDiff I (𝓘(ℝ, V)) ∞ f)
    (W : ∀ x : M, TangentSpace I x)
    (hW : ContMDiff I I.tangent ∞
      (fun x => (TotalSpace.mk' E x (W x) : TangentBundle I M))) :
    ContMDiff I (𝓘(ℝ, V)) ∞
      (fun x => (mfderiv I (𝓘(ℝ, V)) f x : E →L[ℝ] V) (W x)) := by
  have hT : ContMDiff I.tangent (𝓘(ℝ, V)).tangent ∞
      (tangentMap I (𝓘(ℝ, V)) f) :=
    hf.contMDiff_tangentMap (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hS := (contMDiff_snd_tangentBundle_modelSpace V (𝓘(ℝ, V)) (n := ∞)).comp
    (hT.comp hW)
  exact hS

end TangentImages

section JointFrame

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup (𝓘(ℝ, E)) ∞ G]

/-- The actual builtin invariant frame is jointly smooth in its basepoint and
its input in the actual tangent space at one, typed on the underlying model. -/
theorem contMDiff_joint_mulInvariantVectorField :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)).tangent ∞
      (fun p : G × E =>
        (TotalSpace.mk' E p.1
          (mulInvariantVectorField (p.2 : GroupLieAlgebra (𝓘(ℝ, E)) G) p.1) :
          TangentBundle (𝓘(ℝ, E)) G)) := by
  let Z : G × E → TangentBundle (𝓘(ℝ, E)) G :=
    fun p => TotalSpace.mk' E p.1 0
  let F : G × E → TangentBundle (𝓘(ℝ, E)) G :=
    fun p => TotalSpace.mk' E (1 : G) p.2
  have hZ : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)).tangent ∞ Z :=
    (contMDiff_zeroSection _ _).comp contMDiff_fst
  have hF : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)).tangent ∞ F :=
    (contMDiff_const_tangentFiber (I := 𝓘(ℝ, E)) (1 : G)).comp contMDiff_snd
  let F₁ : G × E →
      TangentBundle (𝓘(ℝ, E)) G × TangentBundle (𝓘(ℝ, E)) G := fun p => (Z p, F p)
  have S₁ : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))
      ((𝓘(ℝ, E)).tangent.prod (𝓘(ℝ, E)).tangent) ∞ F₁ := hZ.prodMk hF
  let F₂ : TangentBundle (𝓘(ℝ, E)) G × TangentBundle (𝓘(ℝ, E)) G →
      TangentBundle ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (G × G) :=
    (equivTangentBundleProd (𝓘(ℝ, E)) G (𝓘(ℝ, E)) G).symm
  have S₂ : ContMDiff ((𝓘(ℝ, E)).tangent.prod (𝓘(ℝ, E)).tangent)
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (G × G) →
      TangentBundle (𝓘(ℝ, E)) G :=
    tangentMap ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
      (fun p : G × G => p.1 * p.2)
  have S₃ : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))).tangent
      (𝓘(ℝ, E)).tangent ∞ F₃ :=
    (contMDiff_mul (𝓘(ℝ, E)) ∞).contMDiff_tangentMap
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have S := (S₃.comp S₂).comp S₁
  convert! S with p
  · simp [F₁, F₂, F₃, Z, F]
  · simp only [comp_apply, tangentMap, F₃, F₂, F₁, Z, F]
    rw [mfderiv_prod_eq_add_apply
      ((contMDiff_mul (𝓘(ℝ, E)) ∞).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
    simp +instances [mulInvariantVectorField]
    rfl

/-- In particular, the builtin invariant field of every fixed input is C∞ as
an actual tangent section when the actual group structure is C∞. -/
theorem contMDiff_mulInvariantVectorField_infty
    (v : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun A : G => (TotalSpace.mk' E A (mulInvariantVectorField v A) :
        TangentBundle (𝓘(ℝ, E)) G)) :=
  contMDiff_joint_mulInvariantVectorField.comp (contMDiff_id.prodMk contMDiff_const)

end JointFrame

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra

local instance skewSourceSmoothOne {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M] :
    IsManifold (𝓘(ℝ, Skew n)) 1 M :=
  IsManifold.of_le (n := ∞) (show (1 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)

/-- Smoothness of the existing ambientField definition, for any actual smooth
field and any smooth matrix-valued map from the actual Skew-modeled source. -/
theorem ambientField_contMDiff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M]
    (f : M → Mat n) (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (W : M → Skew n)
    (hW : ContMDiff (M := M) (M' := TangentBundle (𝓘(ℝ, Skew n)) M)
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A : M => TotalSpace.mk' (Skew n) A (W A))) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
      (OrthogonalProjectedDerivative.ambientField f W) :=
  contMDiff_mfderiv_apply_field (I := 𝓘(ℝ, Skew n)) f hf W hW

/-- The chosen charted-space structure on the orthogonal group, modelled on skew-symmetric
matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  orthogonalLieGroup n
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n

/-- Joint C∞ regularity of the actual builtin O(n) frame. -/
theorem orthogonal_joint_frame_contMDiff (n : ℕ) :
    ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ × Skew n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝓘(ℝ, Skew n)).prod (𝓘(ℝ, Skew n))) (𝓘(ℝ, Skew n)).tangent ∞
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Skew n =>
        (TotalSpace.mk' (Skew n) p.1
          (mulInvariantVectorField
            (p.2 : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) p.1) :
          TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))) :=
  contMDiff_joint_mulInvariantVectorField

/-- Joint C∞ regularity of the actual builtin SO(n) frame. -/
theorem special_joint_frame_contMDiff (n : ℕ) :
    ContMDiff (M := Frobenius.SpecialOrthogonal n × Skew n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      ((𝓘(ℝ, Skew n)).prod (𝓘(ℝ, Skew n))) (𝓘(ℝ, Skew n)).tangent ∞
      (fun p : Frobenius.SpecialOrthogonal n × Skew n =>
        (TotalSpace.mk' (Skew n) p.1
          (mulInvariantVectorField
            (p.2 : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) p.1) :
          TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))) :=
  contMDiff_joint_mulInvariantVectorField

theorem orthogonal_ambientField_contMDiff {n : ℕ}
    (W : Matrix.orthogonalGroup (Fin n) ℝ → Skew n)
    (hW : ContMDiff (M := Matrix.orthogonalGroup (Fin n) ℝ)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A : Matrix.orthogonalGroup (Fin n) ℝ => TotalSpace.mk' (Skew n) A (W A))) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
      (OrthogonalProjectedDerivative.ambientField
        (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) W) :=
  ambientField_contMDiff _ (contMDiff_orthogonal_val n) W hW

theorem special_ambientField_contMDiff {n : ℕ}
    (W : Frobenius.SpecialOrthogonal n → Skew n)
    (hW : ContMDiff (M := Frobenius.SpecialOrthogonal n)
      (M' := TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
      (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)).tangent ∞
      (fun A : Frobenius.SpecialOrthogonal n => TotalSpace.mk' (Skew n) A (W A))) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
      (OrthogonalProjectedDerivative.ambientField
        (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) W) :=
  ambientField_contMDiff _ (contMDiff_special_val n) W hW

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantFrameRegularity

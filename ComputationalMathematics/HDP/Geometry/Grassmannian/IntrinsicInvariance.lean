import ComputationalMathematics.HDP.Geometry.Grassmannian.IntrinsicAction
import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability

/-! # Orthogonal invariance on the intrinsic Borel Grassmannian -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.RealSubspace.CanonicalLaw

/-- The Borel σ-algebra on the subspaces of `ℝⁿ`. -/
local instance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n
/-- The relative Borel σ-algebra on the `m`-dimensional subspaces of `ℝⁿ`. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

theorem measurable_rotateGrassmannian (n m : ℕ) (U : NumStability.RealOrthogonalGroup n) :
    Measurable (rotateGrassmannian n m U) := by
  apply measurable_comap_iff.mpr
  exact (measurable_rotateSubspace n U).comp (measurableEmbedding_val n m).measurable

theorem rotateGrassmannian_map_val (n m : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (η : Measure (Grassmannian n m)) :
    (η.map (rotateGrassmannian n m U)).map Subtype.val =
      (η.map Subtype.val).map (rotateSubspace n U) := by
  have hval := (measurableEmbedding_val n m).measurable
  rw [Measure.map_map hval (measurable_rotateGrassmannian n m U),
    Measure.map_map (measurable_rotateSubspace n U) hval]
  rfl

/-- Full invariance is preserved and reflected by the actual subspace inclusion. -/
theorem rotateGrassmannian_map_eq_iff (n m : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (η : Measure (Grassmannian n m)) :
    η.map (rotateGrassmannian n m U) = η ↔
      (η.map Subtype.val).map (rotateSubspace n U) = η.map Subtype.val := by
  constructor
  · intro h
    rw [← rotateGrassmannian_map_val, h]
  · intro h
    apply intrinsic_measure_eq n m
    rw [rotateGrassmannian_map_val, h]

/-- The image under an orthogonal change of coordinates is the preimage
under its inverse on the actual Grassmannian. -/
theorem rotateGrassmannian_image (n m : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (A : Set (Grassmannian n m)) :
    rotateGrassmannian n m U '' A = rotateGrassmannian n m U⁻¹ ⁻¹' A := by
  have hInv (V : NumStability.RealOrthogonalGroup n) (E : Grassmannian n m) :
      rotateGrassmannian n m V⁻¹ (rotateGrassmannian n m V E) = E := by
    apply Subtype.ext
    change rotateSubspace n V⁻¹ (rotateSubspace n V E.val) = E.val
    rw [← SpecialOrthogonalOrbit.rotate_mul, inv_mul_cancel,
      SpecialOrthogonalOrbit.rotate_one]
  ext E
  constructor
  · rintro ⟨F, hF, rfl⟩
    change rotateGrassmannian n m U⁻¹ (rotateGrassmannian n m U F) ∈ A
    rwa [hInv]
  · intro hE
    refine ⟨rotateGrassmannian n m U⁻¹ E, hE, ?_⟩
    simpa only [inv_inv] using hInv U⁻¹ E

/-- The source event identity and pushforward form of orthogonal invariance
are equivalent for every measure on the intrinsic Borel space. -/
theorem rotateGrassmannian_invariant_iff_image (n m : ℕ)
    (η : Measure (Grassmannian n m)) :
    (∀ U : NumStability.RealOrthogonalGroup n, η.map (rotateGrassmannian n m U) = η) ↔
    (∀ (U : NumStability.RealOrthogonalGroup n) (A : Set (Grassmannian n m)),
      MeasurableSet A → η (rotateGrassmannian n m U '' A) = η A) := by
  constructor
  · intro h U A hA
    rw [rotateGrassmannian_image,
      ← Measure.map_apply (measurable_rotateGrassmannian n m U⁻¹) hA, h]
  · intro h U
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply (measurable_rotateGrassmannian n m U) hA]
    simpa only [rotateGrassmannian_image, inv_inv] using h U⁻¹ A hA

end NumStability.HDP.RealSubspace.CanonicalLaw

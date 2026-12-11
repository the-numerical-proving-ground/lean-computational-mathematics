import ComputationalMathematics.Geometry.Manifold.FiniteModelLaplacianCalculus
import ComputationalMathematics.Geometry.Manifold.SmoothScalarDensity

/-!
# The genuine metric Laplacian as an endomorphism of smooth functions

The constructed div-grad Laplacian maps actual smooth functions to actual smooth
functions. Its proved differential additivity and real homogeneity give the
actual linear map on the genuine smooth scalar algebra. No operator or linearity
profile is supplied. The original model and all finite dimensions are retained.
This declaration precedes descent to L2; it asserts no closedness or heat flow.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Manifold ContDiff Topology
namespace NumStability.Geometry.Manifold.RiemannianLaplacianSmoothLinear
open FiniteModelRiemannianLaplacian FiniteModelLaplacianCalculus SmoothScalarDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The genuine smooth Laplacian is an actual real-linear endomorphism of the
actual smooth scalar algebra. Smoothness and both linearity laws are proved. -/
def smoothLaplacian : scalarAlgebra (E := E) (M := M) →ₗ[ℝ]
    scalarAlgebra (E := E) (M := M) where
  toFun f := ⟨⟨globalLaplacian g (f : M → ℝ),
    (globalLaplacian_contMDiff g (f : M → ℝ) f.property).continuous⟩,
    globalLaplacian_contMDiff g (f : M → ℝ) f.property⟩
  map_add' f h := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact globalLaplacian_add g (f : M → ℝ) (h : M → ℝ) f.property h.property p
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact globalLaplacian_const_mul g c (f : M → ℝ) f.property p

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation is literally the previously constructed metric div-grad. -/
theorem smoothLaplacian_apply (f : scalarAlgebra (E := E) (M := M)) (p : M) :
    (smoothLaplacian g f : M → ℝ) p = globalLaplacian g (f : M → ℝ) p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth linear operator annihilates every constant function. -/
theorem smoothLaplacian_const (c : ℝ) :
    smoothLaplacian g (c • (1 : scalarAlgebra (E := E) (M := M))) = 0 := by
  have hone : smoothLaplacian g (1 : scalarAlgebra (E := E) (M := M)) = 0 := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact globalLaplacian_const g 1 p
  rw [map_smul, hone]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro p
  change c * (0 : ℝ) = 0
  exact mul_zero c

end NumStability.Geometry.Manifold.RiemannianLaplacianSmoothLinear

import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianSmoothLinear
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothL2Core
import ComputationalMathematics.Geometry.Manifold.FiniteModelNormalizedLaplacian
import ComputationalMathematics.Analysis.InnerProductSpace.DenseSymmetricGraph
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual metric Laplacian on its genuine dense smooth L2 domain

The actual smooth div-grad is linear and symmetric for the actual normalized
metric volume. Symmetry proves that its L2 value does not depend on a smooth
representative, without assuming full support or injectivity of the inclusion.
The representative-independent value therefore constructs the actual operator on the
previously proved dense smooth L2 range. Genuine Green and positivity prove
symmetry and nonpositivity; actual graph closure is single valued by density.
No operator, density, Green or closability profile is supplied. Selfadjointness,
Markov properties and heat-flow construction remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianLaplacianL2
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianSmoothLinear
open RiemannianVolumeGluing RiemannianVolumeMass FiniteModelNormalizedLaplacian
open FiniteModelRiemannianLaplacian
open NumStability.Analysis.InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual linear smooth-function inclusion into actual normalized L2. -/
def smoothInclusion : scalarAlgebra (E := E) (M := M) →ₗ[ℝ]
    Lp ℝ (2 : ℝ≥0∞) (normalizedChartVolume g e) :=
  (normalizedContinuousToL2 g e).toLinearMap.domRestrict
    (scalarAlgebra (E := E) (M := M)).toSubmodule

set_option backward.isDefEq.respectTransparency false in
/-- Actual continuous inclusion and the genuine L2 inner product give the
pointwise-product integral against the same actual probability. -/
theorem inner_smoothInclusion (f h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e f) (smoothInclusion g e h) =
      ∫ p, (f : M → ℝ) p * (h : M → ℝ) p ∂normalizedChartVolume g e := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  change inner ℝ (ContinuousMap.toLp 2 (normalizedChartVolume g e) ℝ (f : C(M, ℝ)))
    (ContinuousMap.toLp 2 (normalizedChartVolume g e) ℝ (h : C(M, ℝ))) = _
  simpa [mul_comm] using ContinuousMap.inner_toLp (normalizedChartVolume g e)
    (f : C(M, ℝ)) (h : C(M, ℝ))

variable [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine normalized Green gives symmetry before choosing representatives. -/
theorem smoothLaplacian_symmetric (f h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e (smoothLaplacian g f)) (smoothInclusion g e h) =
      inner ℝ (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g h)) := by
  rw [inner_smoothInclusion, inner_smoothInclusion]
  have hs := (normalizedLaplacian_integral_symm g e (f : M → ℝ) (h : M → ℝ)
    f.property h.property).2.2
  simpa only [smoothLaplacian_apply, mul_comm] using hs.symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric positivity and Green give nonpositivity on smooth classes. -/
theorem smoothLaplacian_nonpos (f : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f)) ≤ 0 := by
  rw [inner_smoothInclusion]
  exact (normalizedLaplacian_dirichlet_nonpos g e (f : M → ℝ) f.property).2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Symmetry, applied to f and Lf, proves independence of the smooth
representative in L2. No full-support or inclusion-injectivity profile is used. -/
theorem smoothInclusion_kernel_stable :
    LinearMap.ker (smoothInclusion g e) ≤
      LinearMap.ker ((smoothInclusion g e).comp (smoothLaplacian g)) := by
  intro f hf
  change smoothInclusion g e f = 0 at hf
  change smoothInclusion g e (smoothLaplacian g f) = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hs := smoothLaplacian_symmetric g e f (smoothLaplacian g f)
  rw [hf, inner_zero_left] at hs
  exact hs

private def smoothRepresentative (u : normalizedSmoothDomain g e) :
    scalarAlgebra (E := E) (M := M) := Classical.choose u.property

omit [T2Space M] in
private theorem smoothRepresentative_image (u : normalizedSmoothDomain g e) :
    smoothInclusion g e (smoothRepresentative g e u) = (u : Lp ℝ 2 (normalizedChartVolume g e)) :=
  Classical.choose_spec u.property

set_option backward.isDefEq.respectTransparency false in
private theorem image_laplacian_eq (f h : scalarAlgebra (E := E) (M := M))
    (heq : smoothInclusion g e f = smoothInclusion g e h) :
    smoothInclusion g e (smoothLaplacian g f) = smoothInclusion g e (smoothLaplacian g h) := by
  have hz : f - h ∈ LinearMap.ker (smoothInclusion g e) := by
    change smoothInclusion g e (f - h) = 0
    rw [LinearMap.map_sub (smoothInclusion g e) f h, heq, sub_self]
  have ho := smoothInclusion_kernel_stable g e hz
  change smoothInclusion g e (smoothLaplacian g (f - h)) = 0 at ho
  let F : scalarAlgebra (E := E) (M := M) →ₗ[ℝ]
      Lp ℝ 2 (normalizedChartVolume g e) := (smoothInclusion g e).comp (smoothLaplacian g)
  have hF : F (f - h) = 0 := ho
  have hd : F f - F h = 0 := (LinearMap.map_sub F f h).symm.trans hF
  exact sub_eq_zero.mp hd

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric Laplacian descends to its actual dense smooth L2 range.
A genuine smooth preimage is chosen from range membership; the proved kernel
inclusion makes the result independent of that choice. No quotient norm or
bounded-operator structure is needed for this algebraic construction. -/
def laplacianOnL2Domain : normalizedSmoothDomain g e →ₗ[ℝ]
    Lp ℝ (2 : ℝ≥0∞) (normalizedChartVolume g e) where
  toFun u := smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e u))
  map_add' u v := by
    have hi : smoothInclusion g e (smoothRepresentative g e (u + v)) =
        smoothInclusion g e (smoothRepresentative g e u + smoothRepresentative g e v) := by
      rw [map_add, smoothRepresentative_image, smoothRepresentative_image, smoothRepresentative_image]
      rfl
    calc
      smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e (u + v))) =
          smoothInclusion g e (smoothLaplacian g
            (smoothRepresentative g e u + smoothRepresentative g e v)) :=
        image_laplacian_eq g e _ _ hi
      _ = smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e u)) +
          smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e v)) := by
        rw [map_add, map_add]
  map_smul' c u := by
    have hi : smoothInclusion g e (smoothRepresentative g e (c • u)) =
        smoothInclusion g e (c • smoothRepresentative g e u) := by
      rw [map_smul, smoothRepresentative_image, smoothRepresentative_image]
      rfl
    calc
      smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e (c • u))) =
          smoothInclusion g e (smoothLaplacian g (c • smoothRepresentative g e u)) :=
        image_laplacian_eq g e _ _ hi
      _ = c • smoothInclusion g e (smoothLaplacian g (smoothRepresentative g e u)) := by
        rw [map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- On every actual smooth representative the descended operator is exactly
its genuine metric Laplacian class. -/
theorem laplacianOnL2Domain_apply (f : scalarAlgebra (E := E) (M := M)) :
    laplacianOnL2Domain g e ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩ =
      smoothInclusion g e (smoothLaplacian g f) := by
  exact image_laplacian_eq g e _ f (smoothRepresentative_image g e _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual dense-domain L2 operator is genuinely symmetric. -/
theorem laplacianOnL2Domain_symmetric (u v : normalizedSmoothDomain g e) :
    inner ℝ (laplacianOnL2Domain g e u) (v : Lp ℝ 2 (normalizedChartVolume g e)) =
      inner ℝ (u : Lp ℝ 2 (normalizedChartVolume g e)) (laplacianOnL2Domain g e v) := by
  rcases u with ⟨u, ⟨f, rfl⟩⟩
  rcases v with ⟨v, ⟨h, rfl⟩⟩
  change inner ℝ
    (laplacianOnL2Domain g e ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩) (smoothInclusion g e h) =
    inner ℝ (smoothInclusion g e f)
      (laplacianOnL2Domain g e ⟨smoothInclusion g e h, ⟨h, rfl⟩⟩)
  rw [laplacianOnL2Domain_apply, laplacianOnL2Domain_apply]
  exact smoothLaplacian_symmetric g e f h

set_option backward.isDefEq.respectTransparency false in
/-- The actual dense-domain L2 operator is nonpositive. -/
theorem laplacianOnL2Domain_nonpos (u : normalizedSmoothDomain g e) :
    inner ℝ (u : Lp ℝ 2 (normalizedChartVolume g e)) (laplacianOnL2Domain g e u) ≤ 0 := by
  rcases u with ⟨u, ⟨f, rfl⟩⟩
  change inner ℝ (smoothInclusion g e f)
    (laplacianOnL2Domain g e ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩) ≤ 0
  rw [laplacianOnL2Domain_apply]
  exact smoothLaplacian_nonpos g e f

set_option backward.isDefEq.respectTransparency false in
/-- The actual graph closure is single valued: true actual smooth density and
proved operator symmetry discharge every hypothesis of the closability lemma. -/
theorem laplacianOnL2Domain_closable [T3Space M] {x y y' : Lp ℝ 2 (normalizedChartVolume g e)}
    (hy : (x, y) ∈ DenseSymmetricGraph.closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (hy' : (x, y') ∈ DenseSymmetricGraph.closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    y = y' :=
  DenseSymmetricGraph.closedGraph_fiber_unique (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
    (normalizedSmoothDomain_dense g e) (laplacianOnL2Domain_symmetric g e) hy hy'

end NumStability.Geometry.Manifold.RiemannianLaplacianL2

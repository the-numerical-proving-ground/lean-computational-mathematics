import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEnergyCore
import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianL2

/-!
# The actual metric Dirichlet energy as positive-definite core data

The actual symmetric nonpositive dense-domain metric Laplacian supplies the
proved hypotheses of the coercive energy construction. On actual smooth
representatives its inner product is exactly the L2 pairing plus the integral
of the actual metric gradient pairing. This explicit core data installs no new
norm on the original model, manifold, tangent spaces or L2 domain. A separate
energy completion is still required to construct the analytic heat flow.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianDirichletEnergy
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianVolumeGluing FiniteModelNormalizedLaplacian FiniteModelRiemannianGradient
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized metric Laplacian yields genuine coercive positive
core data, with symmetry and nonpositivity proved rather than supplied. -/
@[instance_reducible]
def dirichletEnergyCore : _root_.InnerProductSpace.Core ℝ (normalizedSmoothDomain g e) :=
  energyCore (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
    (laplacianOnL2Domain_symmetric g e) (laplacianOnL2Domain_nonpos g e)

set_option backward.isDefEq.respectTransparency false in
/-- On genuine smooth classes the core is precisely the actual L2 pairing
plus actual metric gradient energy, by the same normalized-volume Green law. -/
theorem dirichletEnergyCore_on_smooth (f h : scalarAlgebra (E := E) (M := M)) :
    (dirichletEnergyCore g e).inner
      ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩ ⟨smoothInclusion g e h, ⟨h, rfl⟩⟩ =
      (∫ p, (f : M → ℝ) p * (h : M → ℝ) p ∂normalizedChartVolume g e) +
        (∫ p, g.inner p (globalGradient g (f : M → ℝ) p) (globalGradient g (h : M → ℝ) p)
          ∂normalizedChartVolume g e) := by
  change inner ℝ (smoothInclusion g e f) (smoothInclusion g e h) -
    inner ℝ (smoothInclusion g e f)
      (laplacianOnL2Domain g e ⟨smoothInclusion g e h, ⟨h, rfl⟩⟩) = _
  rw [laplacianOnL2Domain_apply, inner_smoothInclusion, inner_smoothInclusion]
  change (∫ p, (f : M → ℝ) p * (h : M → ℝ) p ∂normalizedChartVolume g e) -
    (∫ p, (f : M → ℝ) p * FiniteModelRiemannianLaplacian.globalLaplacian g (h : M → ℝ) p
      ∂normalizedChartVolume g e) = _
  rw [(normalizedLaplacian_green_identity g e (f : M → ℝ) (h : M → ℝ)
    f.property h.property).2.2, sub_neg_eq_add]

end NumStability.Geometry.Manifold.RiemannianDirichletEnergy

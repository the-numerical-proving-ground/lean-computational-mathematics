import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEnergyEmbedding
import ComputationalMathematics.Geometry.Manifold.RiemannianDirichletEnergy

/-!
# The genuine Riemannian energy Hilbert space

The actual metric Laplacian on its actual normalized smooth L2 domain supplies
all algebraic operator fields through the proved Green identity. Its energy
completion and completed inclusion are actual constructions. Their injectivity,
dense image and contraction are derived, with no supplied analytic operator,
volume law or embedding profile. The squared energy norm on smooth representatives is
the integral of the function squared plus the actual integrated squared metric gradient.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianEnergyHilbert
open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianVolumeGluing RiemannianDirichletEnergy FiniteModelRiemannianGradient
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.Analysis.InnerProductSpace.DirichletEnergyEmbedding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩


set_option backward.isDefEq.respectTransparency false in
/-- All fields are proved properties of the actual metric Laplacian. -/
def actualOperator : Operator (normalizedSmoothDomain g e) where
  op := laplacianOnL2Domain g e
  symmetric := laplacianOnL2Domain_symmetric g e
  nonpos := laplacianOnL2Domain_nonpos g e

/-- The actual completion of the metric energy carrier, with its distinct norm. -/
abbrev energyHilbert := EnergyHilbertSpace (actualOperator g e)

set_option backward.isDefEq.respectTransparency false in
/-- The actual bounded inclusion into L2 of the actual normalized metric volume. -/
def energyInclusion : energyHilbert g e →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  completedInclusion (actualOperator g e)

/-- The constructed inclusion is injective by genuine energy duality. -/
theorem energyInclusion_injective : Function.Injective (energyInclusion g e) :=
  completedInclusion_injective (actualOperator g e)

/-- The actual smooth density theorem gives dense image of the completed inclusion. -/
theorem energyInclusion_denseRange : DenseRange (energyInclusion g e) :=
  completedInclusion_denseRange (actualOperator g e) (normalizedSmoothDomain_dense g e)

/-- Actual metric energy coercivity gives the sharp inclusion bound. -/
theorem energyInclusion_norm_le (u : energyHilbert g e) : ‖energyInclusion g e u‖ ≤ ‖u‖ :=
  completedInclusion_norm_le (actualOperator g e) u

/-- The original smooth function as an actual energy vector. -/
def smoothEnergyVector (f : scalarAlgebra (E := E) (M := M)) : EnergyVector (actualOperator g e) :=
  ⟨⟨smoothInclusion g e f, ⟨f, rfl⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The completion inclusion agrees with the same actual smooth L2 class. -/
theorem energyInclusion_on_smooth (f : scalarAlgebra (E := E) (M := M)) :
    energyInclusion g e ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
      energyHilbert g e) = smoothInclusion g e f :=
  completedInclusion_coe (actualOperator g e) (smoothEnergyVector g e f)

set_option backward.isDefEq.respectTransparency false in
/-- The new energy norm has its literal Riemannian integral interpretation. -/
theorem smoothEnergyVector_norm_sq (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothEnergyVector g e f‖ ^ 2 =
      (∫ p, (f : M → ℝ) p * (f : M → ℝ) p ∂normalizedChartVolume g e) +
      (∫ p, g.inner p (globalGradient g (f : M → ℝ) p) (globalGradient g (f : M → ℝ) p)
        ∂normalizedChartVolume g e) := by
  rw [energyVector_norm_sq]
  exact dirichletEnergyCore_on_smooth g e f f

end NumStability.Geometry.Manifold.RiemannianEnergyHilbert

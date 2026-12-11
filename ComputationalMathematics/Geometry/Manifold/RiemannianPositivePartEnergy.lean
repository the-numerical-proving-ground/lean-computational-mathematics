import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothContractionEnergy
import ComputationalMathematics.Analysis.SpecialFunctions.SmoothPositivePart

/-!
# Actual smooth energy bounds for the explicit positive-part regularization

The concrete square-root function supplies every scalar smoothness,
normalization and derivative-bound premise in the actual metric energy
contraction theorem. This produces the literal normalized-volume gradient
integral bound (with BOTH integrabilities), the original L2 inclusion norm
bound and the actual smooth energy-vector norm bound. Only a positive scalar
parameter and an actual smooth input remain as premises. No completed-form
closure, heat positivity or pointwise Markov property is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianPositivePartEnergy

open SmoothScalarDensity RiemannianVolumeGluing RiemannianLaplacianL2
open RiemannianEnergyHilbert FiniteModelRiemannianGradient RiemannianSmoothContractionEnergy
open NumStability.Analysis.SpecialFunctions.SmoothPositivePart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- The actual bundled smooth square-root regularization of a smooth input. -/
def regularizedSmooth (δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) : scalarAlgebra (E := E) (M := M) :=
  smoothComposition (regularization δ) (contDiff_regularization hδ) f

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit regularization contracts the actual gradient-energy integral;
BOTH integrabilities are derived, with no scalar contraction hypothesis supplied. -/
theorem regularization_gradient_energy_integral_le (δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) :
    Integrable (fun p => g.inner p
      (globalGradient g (regularizedSmooth δ hδ f : M → ℝ) p)
      (globalGradient g (regularizedSmooth δ hδ f : M → ℝ) p)) (normalizedChartVolume g e) ∧
    Integrable (fun p => g.inner p
      (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p)) (normalizedChartVolume g e) ∧
    (∫ p, g.inner p (globalGradient g (regularizedSmooth δ hδ f : M → ℝ) p)
      (globalGradient g (regularizedSmooth δ hδ f : M → ℝ) p) ∂normalizedChartVolume g e) ≤
    (∫ p, g.inner p (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p) ∂normalizedChartVolume g e) :=
  gradient_energy_integral_comp_le g e (regularization δ) (contDiff_regularization hδ)
    (abs_deriv_regularization_le_one hδ) f

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- The literal zero value and proved derivative bound give contraction in the
existing normalized L2 norm, with no pointwise or analytic profile premise. -/
theorem regularization_smoothInclusion_norm_le (δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothInclusion g e (regularizedSmooth δ hδ f)‖ ≤ ‖smoothInclusion g e f‖ :=
  smoothInclusion_comp_norm_le g e (regularization δ) (contDiff_regularization hδ)
    (regularization_zero hδ) (abs_deriv_regularization_le_one hδ) f

set_option backward.isDefEq.respectTransparency false in
/-- The concrete regularization contracts the actual smooth energy norm,
using the separate actual gradient integral and L2 bounds. -/
theorem regularization_smoothEnergyVector_norm_le (δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothEnergyVector g e (regularizedSmooth δ hδ f)‖ ≤ ‖smoothEnergyVector g e f‖ :=
  smoothEnergyVector_comp_norm_le g e (regularization δ) (contDiff_regularization hδ)
    (regularization_zero hδ) (abs_deriv_regularization_le_one hδ) f

end NumStability.Geometry.Manifold.RiemannianPositivePartEnergy

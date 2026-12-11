import ComputationalMathematics.Geometry.Manifold.FiniteModelMetricBochner
import ComputationalMathematics.Geometry.Manifold.FiniteModelNormalizedLaplacian
import Mathlib.Tactic.Linarith

/-!
# Integrated Bochner identity for actual normalized Riemannian volume

The genuine zero-mean Laplacian and metric Green formula identify the integral
of the actual Gamma2 with the squared Laplacian integral. The proved pointwise
Bochner inequality then gives the actual completed unit-Ricci lower constant
times gradient energy as a lower bound. Integrability follows from the same
actual smoothness and Green formulas. The original model, metric, tangent
structures and normalized volume are retained in every finite dimension,
including zero; nonemptiness supplies the probability normalization.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology Manifold ContDiff

namespace NumStability.Geometry.Manifold.RiemannianIntegratedBochner

open FiniteModelMetricBochner FiniteModelNormalizedLaplacian
open FiniteModelRiemannianLaplacian RiemannianVolumeMass RiemannianVolumeGluing
open FiniteModelUnitTangentCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The literal Gamma2 is integrable for the actual normalized metric volume. -/
theorem gamma2_integrable (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    Integrable (gamma2 g f) (normalizedChartVolume g e) := by
  have hL := globalLaplacian_contMDiff g f f.contMDiff
  have hcross : Integrable (gamma g f (globalLaplacian g f)) (normalizedChartVolume g e) :=
    (normalizedLaplacian_green_identity g e f (globalLaplacian g f) f.contMDiff hL).2.1
  have hgamma := gamma_contMDiff g f f
  have hLap := (normalizedLaplacian_integrable_integral_zero g e (gamma g f f) hgamma).1
  exact (hLap.const_mul (1 / 2 : ℝ)).sub hcross

/-- Genuine zero mean of the Laplacian and metric Green give the exact
integral of Gamma2, without an operator-domain or integration profile. -/
theorem integral_gamma2_eq_laplacian_sq (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    (∫ p, gamma2 g f p ∂normalizedChartVolume g e) =
      ∫ p, (globalLaplacian g f p) ^ 2 ∂normalizedChartVolume g e := by
  have hL := globalLaplacian_contMDiff g f f.contMDiff
  have hgamma := gamma_contMDiff g f f
  obtain ⟨hLap, hzero⟩ :=
    normalizedLaplacian_integrable_integral_zero g e (gamma g f f) hgamma
  have hcross : Integrable (gamma g f (globalLaplacian g f)) (normalizedChartVolume g e) :=
    (normalizedLaplacian_green_identity g e f (globalLaplacian g f) f.contMDiff hL).2.1
  have hGreen := (normalizedLaplacian_green_identity g e (globalLaplacian g f) f
    hL f.contMDiff).2.2
  have hsym : (∫ p, g.inner p
      (FiniteModelRiemannianGradient.globalGradient g (globalLaplacian g f) p)
      (FiniteModelRiemannianGradient.globalGradient g f p) ∂normalizedChartVolume g e) =
      ∫ p, gamma g f (globalLaplacian g f) p ∂normalizedChartVolume g e := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => g.symm p _ _
  rw [hsym] at hGreen
  change (∫ p, (1 / 2 : ℝ) * globalLaplacian g (gamma g f f) p -
      gamma g f (globalLaplacian g f) p ∂normalizedChartVolume g e) = _
  rw [integral_sub (hLap.const_mul (1 / 2 : ℝ)) hcross, integral_const_mul, hzero, mul_zero, zero_sub]
  simpa only [pow_two] using hGreen.symm

/-- The actual completed unit-Ricci constant bounds the smooth gradient
energy by the actual squared Laplacian integral, in every finite dimension. -/
theorem completedRicci_mul_gradient_energy_le_laplacian_sq (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    completedRicciLowerConstant g *
        (∫ p, gamma g f f p ∂normalizedChartVolume g e) ≤
      ∫ p, (globalLaplacian g f p) ^ 2 ∂normalizedChartVolume g e := by
  have hgamma := (normalizedLaplacian_green_identity g e f f f.contMDiff f.contMDiff).2.1
  rw [← integral_gamma2_eq_laplacian_sq g e f, ← integral_const_mul]
  exact integral_mono (hgamma.const_mul _) (gamma2_integrable g e f)
    (gamma2_ge_completedRicci_mul_gamma g f)

end NumStability.Geometry.Manifold.RiemannianIntegratedBochner

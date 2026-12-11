import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGammaApproximation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyLimit

/-!
# Actual Fisher and entropy convergence under positive polynomial smoothing

A common positive lower bound allows the globally continuous scalar map
x ↦ 1/max(a,x) to agree with the true reciprocal on every actual range.
Original-norm Gamma/function convergence, continuous postcomposition and the
Haar integral CLM prove Fisher convergence. Entropy continuity handles the
same smoothings. Clipping is only an auxiliary proof map; the Fisher integral
is unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothingFisherConvergence
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialKernelSmoothing OrthogonalFrameScalarCalculus
  OrthogonalFrameGammaTwo OrthogonalPolynomialKernelGraphApproximation
  OrthogonalPolynomialKernelGammaApproximation OrthogonalPositivePolynomialHeat
  OrthogonalPolynomialEntropyLimit OrthogonalContinuousHeatLaws
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The special orthogonal group carries the Borel σ-algebra of the Frobenius topology. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- Actual positive kernel smoothings have convergent actual Fisher integrals. -/
theorem fisher_smoothing_integral_tendsto {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    Tendsto (fun m : ℕ => ∫ A,
      specialFrameGamma (smoothing n m (smoothToContinuous n g)) A /
        smoothing n m (smoothToContinuous n g) A ∂probabilityHaar n)
      atTop (𝓝 (∫ A, specialFrameGamma g A / g A ∂probabilityHaar n)) := by
  obtain ⟨a, ha, hlow⟩ := smooth_positive_lower_bound g hg
  let φ : C(ℝ, ℝ) := ⟨fun x => 1 / max a x,
    continuous_const.div (continuous_const.max continuous_id)
      (fun x => ne_of_gt (ha.trans_le (le_max_left a x)))⟩
  let G := fun m => smoothToContinuous n (smoothing n m (smoothToContinuous n g))
  let Q := fun m => smoothToContinuous n (specialFrameGamma (smoothing n m (smoothToContinuous n g)))
  have hG : Tendsto G atTop (𝓝 (smoothToContinuous n g)) := smoothing_continuous_tendsto n g
  have hQ : Tendsto Q atTop (𝓝 (smoothToContinuous n (specialFrameGamma g))) :=
    gamma_smoothing_continuous_tendsto n g
  have hInv : Tendsto (fun m => φ.comp (G m)) atTop (𝓝 (φ.comp (smoothToContinuous n g))) :=
    φ.continuous_postcomp.continuousAt.tendsto.comp hG
  have hProd := hQ.mul hInv
  have hMean : Tendsto (fun m => continuousHaarMean n (Q m * φ.comp (G m))) atTop
      (𝓝 (continuousHaarMean n (smoothToContinuous n (specialFrameGamma g) *
        φ.comp (smoothToContinuous n g)))) :=
    (continuousHaarMean n).continuous.continuousAt.tendsto.comp hProd
  have hseq (m : ℕ) : continuousHaarMean n (Q m * φ.comp (G m)) =
      ∫ A, specialFrameGamma (smoothing n m (smoothToContinuous n g)) A /
        smoothing n m (smoothToContinuous n g) A ∂probabilityHaar n := by
    rw [continuousHaarMean_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun A => by
      change specialFrameGamma (smoothing n m (smoothToContinuous n g)) A *
        (1 / max a (smoothing n m (smoothToContinuous n g) A)) = _
      rw [max_eq_right (smoothing_lower_bound n m (smoothToContinuous n g) a hlow A)]
      simp only [div_eq_mul_inv, one_mul]
  have hlimit : continuousHaarMean n (smoothToContinuous n (specialFrameGamma g) *
      φ.comp (smoothToContinuous n g)) =
      ∫ A, specialFrameGamma g A / g A ∂probabilityHaar n := by
    rw [continuousHaarMean_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun A => by
      change specialFrameGamma g A * (1 / max a (g A)) = _
      rw [max_eq_right (hlow A)]
      simp only [div_eq_mul_inv, one_mul]
  have hfun : (fun m => continuousHaarMean n (Q m * φ.comp (G m))) =
      (fun m => ∫ A, specialFrameGamma (smoothing n m (smoothToContinuous n g)) A /
        smoothing n m (smoothToContinuous n g) A ∂probabilityHaar n) := funext hseq
  rw [hfun, hlimit] at hMean
  exact hMean

/-- Existing true entropy continuity applies to the identical actual polynomial smoothing sequence. -/
theorem entropy_smoothing_tendsto {n : ℕ} (g : SmoothFunctions n) :
    Tendsto (fun m : ℕ => NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (smoothing n m (smoothToContinuous n g))) atTop
      (𝓝 (NumStability.Probability.Herbst.entropy (probabilityHaar n) g)) := by
  have h := (continuous_haarEntropy n).continuousAt.tendsto.comp (smoothing_continuous_tendsto n g)
  have hc (f : SmoothFunctions n) : ⇑(smoothToContinuous n f) = ⇑f :=
    funext fun A => smoothToContinuous_apply f A
  simpa only [Function.comp_def, hc] using h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothingFisherConvergence

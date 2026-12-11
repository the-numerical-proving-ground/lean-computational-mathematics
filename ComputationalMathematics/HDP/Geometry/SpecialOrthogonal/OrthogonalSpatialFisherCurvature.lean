import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherIdentity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy

/-!
# Actual spatial curvature bound for Fisher variation

The actual Gamma2 lower bound, multiplied by the positive function and
integrated against Haar, gives the weighted bound. The spatial Fisher identity
then gives J(g) ≤ -2κ I(g), with κ=((n:ℝ)-2)/4. No positivity of κ is required,
so every natural dimension remains. This is a spatial bound, without a time
derivative or entropy inequality.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherCurvature
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalSmoothLogarithm OrthogonalSpatialLogCalculus OrthogonalSpatialFisherIdentity
  OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo OrthogonalHaarEnergy
  OrthogonalHaarIntegrationByParts
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

theorem fisher_integral_nonneg {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    0 ≤ ∫ A, specialFrameGamma g A / g A ∂probabilityHaar n :=
  integral_nonneg fun A => div_nonneg (specialFrameGamma_nonneg g A) (hg A).le

/-- The actual Γ₂ bound and logarithm formula give the genuine integrated weighted inequality. -/
theorem weightedGamma2_log_ge {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    (((n : ℝ) - 2) / 4) * (∫ A, specialFrameGamma g A / g A ∂probabilityHaar n) ≤
      ∫ A, g A * specialFrameGamma2 (smoothLog g hg) A ∂probabilityHaar n := by
  have hI : Integrable (fun A => specialFrameGamma g A / g A) (probabilityHaar n) := by
    have hi := special_smooth_integrable (specialFrameGamma g * smoothInv g hg)
    change Integrable (fun A => specialFrameGamma g A * (g A)⁻¹) (probabilityHaar n) at hi
    simpa only [div_eq_mul_inv] using hi
  have hG : Integrable (fun A => g A * specialFrameGamma2 (smoothLog g hg) A)
      (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using!
      special_smooth_integrable (g * specialFrameGamma2 (smoothLog g hg))
  have hp (A : SpecialOrthogonal n) :
      (((n : ℝ) - 2) / 4) * (specialFrameGamma g A / g A) ≤
        g A * specialFrameGamma2 (smoothLog g hg) A := by
    calc
      _ = g A * ((((n : ℝ) - 2) / 4) * specialFrameGamma (smoothLog g hg) A) := by
        rw [frameGamma_smoothLog_apply]
        field_simp [ne_of_gt (hg A)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (specialFrameGamma2_ge (smoothLog g hg) A) (hg A).le
  have h := integral_mono (hI.const_mul (((n : ℝ) - 2) / 4)) hG hp
  simpa only [integral_const_mul] using h

/-- The literal spatial J obeys the actual SO curvature rate, with no κ>0 premise. -/
theorem spatialFisherVariation_le {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    spatialFisherVariation g ≤
      -2 * (((n : ℝ) - 2) / 4) * (∫ A, specialFrameGamma g A / g A ∂probabilityHaar n) := by
  have h := mul_le_mul_of_nonpos_left (weightedGamma2_log_ge g hg) (by norm_num : (-2 : ℝ) ≤ 0)
  rw [spatialFisher_identity g hg]
  calc
    _ ≤ -2 * ((((n : ℝ) - 2) / 4) *
        (∫ A, specialFrameGamma g A / g A ∂probabilityHaar n)) := h
    _ = _ := by ring

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherCurvature

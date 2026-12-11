import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialLogCalculus
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy

/-!
# Spatial Fisher variation for the actual invariant-frame operator

Strict positivity is explicit. Haar integration by parts and polarized Gamma
symmetry reduce both the literal Fisher variation integral and minus twice
the weighted actual Gamma2 of log g to the same two integrals. This is a
spatial identity, without a time derivative or heat-flow assertion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherIdentity
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalSmoothLogarithm OrthogonalSpatialLogCalculus OrthogonalFrameScalarCalculus
  OrthogonalFrameGammaTwo OrthogonalPolynomialHeatInterpolation OrthogonalHaarEnergy
  OrthogonalHaarIntegrationByParts
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

private theorem quotient_integrable {n : ℕ} (f g : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) (k : ℕ) :
    Integrable (fun A => f A / (g A)^k) (probabilityHaar n) := by
  have hi := special_smooth_integrable (f * (smoothInv g hg)^k)
  apply hi.congr
  exact ae_of_all _ fun A => by
    change (ContMDiffMap.evalRingHom A) (f * (smoothInv g hg)^k) = f A / (g A)^k
    rw [map_mul, map_pow]
    change f A * ((g A)⁻¹)^k = f A / (g A)^k
    simp only [div_eq_mul_inv, inv_pow]

/-- This is derived directly from actual Haar IBP and actual Gamma symmetry. -/
private theorem integral_cross_eq_neg_L_mul {n : ℕ} (f h : SmoothFunctions n) :
    (∫ A, crossGamma n f h A ∂probabilityHaar n) =
      -(∫ A, specialFrameSumSquares f A * h A ∂probabilityHaar n) := by
  have he := integral_mul_generator_eq_neg_crossGamma h f
  rw [crossGamma_symm h f] at he
  have hc : (∫ A, h A * specialFrameSumSquares f A ∂probabilityHaar n) =
      ∫ A, specialFrameSumSquares f A * h A ∂probabilityHaar n := by
    apply integral_congr_ae
    exact ae_of_all _ fun A => mul_comm _ _
  rw [hc] at he
  linarith

private theorem integral_Lg_Llogg {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    (∫ A, specialFrameSumSquares g A * specialFrameSumSquares (smoothLog g hg) A
      ∂probabilityHaar n) =
      (∫ A, (specialFrameSumSquares g A)^2 / g A ∂probabilityHaar n) -
      (∫ A, specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n) := by
  have h1 : Integrable (fun A => (specialFrameSumSquares g A)^2 / g A) (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply, pow_two, pow_one] using
      quotient_integrable (specialFrameSumSquares g * specialFrameSumSquares g) g hg 1
  have h2 : Integrable (fun A => specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2)
      (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using
      quotient_integrable (specialFrameGamma g * specialFrameSumSquares g) g hg 2
  calc
    _ = ∫ A, (specialFrameSumSquares g A)^2 / g A -
        specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n := by
      apply integral_congr_ae
      exact ae_of_all _ fun A => by
        change specialFrameSumSquares g A * specialFrameSumSquares (smoothLog g hg) A = _
        rw [frameSumSquares_smoothLog_apply]
        simp only [div_eq_mul_inv, pow_two]
        ring
    _ = _ := integral_sub h1 h2

/-- The literal spatial Fisher variation; positivity is required in the identities below. -/
def spatialFisherVariation {n : ℕ} (g : SmoothFunctions n) : ℝ :=
  ∫ A, 2 * (crossGamma n g (specialFrameSumSquares g) A / g A) -
    specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n

/-- First reduction using only actual log calculus and actual Haar integration by parts. -/
theorem fisherVariation_reduction {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    spatialFisherVariation g =
      -2 * (∫ A, (specialFrameSumSquares g A)^2 / g A ∂probabilityHaar n) +
      (∫ A, specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n) := by
  have hC : Integrable (fun A => crossGamma n g (specialFrameSumSquares g) A / g A)
      (probabilityHaar n) := by
    simpa only [pow_one] using quotient_integrable (crossGamma n g (specialFrameSumSquares g)) g hg 1
  have hB : Integrable (fun A => specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2)
      (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using
      quotient_integrable (specialFrameGamma g * specialFrameSumSquares g) g hg 2
  have hc : (∫ A, crossGamma n g (specialFrameSumSquares g) A / g A ∂probabilityHaar n) =
      -(∫ A, specialFrameSumSquares g A * specialFrameSumSquares (smoothLog g hg) A
        ∂probabilityHaar n) := by
    have he := integral_mul_generator_eq_neg_crossGamma (specialFrameSumSquares g) (smoothLog g hg)
    rw [crossGamma_symm (specialFrameSumSquares g) (smoothLog g hg)] at he
    simp_rw [crossGamma_smoothLog_apply] at he
    linarith
  unfold spatialFisherVariation
  rw [integral_sub (hC.const_mul 2) hB, integral_const_mul, hc, integral_Lg_Llogg g hg]
  ring

/-- The actual weighted Gamma2 of log g reduces to precisely the same integrals. -/
theorem weightedGamma2_log_reduction {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    -2 * (∫ A, g A * specialFrameGamma2 (smoothLog g hg) A ∂probabilityHaar n) =
      -2 * (∫ A, (specialFrameSumSquares g A)^2 / g A ∂probabilityHaar n) +
      (∫ A, specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n) := by
  let u := smoothLog g hg
  have hΓ2 : specialFrameGamma2 u =
      (1/2 : ℝ) • specialFrameSumSquares (specialFrameGamma u) -
        crossGamma n u (specialFrameSumSquares u) := by
    rw [crossGamma_apply]
    rfl
  have hpoint (A : SpecialOrthogonal n) :
      (-2 : ℝ) * (g A * specialFrameGamma2 u A) =
        -(g A * specialFrameSumSquares (specialFrameGamma u) A) +
          2 * crossGamma n g (specialFrameSumSquares u) A := by
    rw [hΓ2]
    change (-2 : ℝ) * (g A * ((1/2 : ℝ) * specialFrameSumSquares (specialFrameGamma u) A -
      crossGamma n u (specialFrameSumSquares u) A)) = _
    have hc := crossGamma_smoothLog_apply g (specialFrameSumSquares u) hg A
    change crossGamma n u (specialFrameSumSquares u) A =
      crossGamma n g (specialFrameSumSquares u) A / g A at hc
    rw [hc]
    field_simp [ne_of_gt (hg A)]
    ring
  have hi1 : Integrable (fun A => g A * specialFrameSumSquares (specialFrameGamma u) A)
      (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using!
      special_smooth_integrable (g * specialFrameSumSquares (specialFrameGamma u))
  have hi2 := special_smooth_integrable (crossGamma n g (specialFrameSumSquares u))
  have hi1neg : Integrable (fun A => -(g A * specialFrameSumSquares (specialFrameGamma u) A))
      (probabilityHaar n) := hi1.neg
  have hi2twice : Integrable (fun A => 2 * crossGamma n g (specialFrameSumSquares u) A)
      (probabilityHaar n) := hi2.const_mul 2
  have hp := integral_congr_ae (ae_of_all (probabilityHaar n) hpoint)
  rw [integral_const_mul, integral_add hi1neg hi2twice, integral_neg, integral_const_mul] at hp
  have hfirst : (∫ A, g A * specialFrameSumSquares (specialFrameGamma u) A ∂probabilityHaar n) =
      ∫ A, specialFrameSumSquares g A * specialFrameGamma u A ∂probabilityHaar n := by
    have he := integral_mul_generator_eq_neg_crossGamma g (specialFrameGamma u)
    rw [integral_cross_eq_neg_L_mul g (specialFrameGamma u), neg_neg] at he
    exact he
  rw [hfirst, integral_cross_eq_neg_L_mul g (specialFrameSumSquares u)] at hp
  have hGamma : (∫ A, specialFrameSumSquares g A * specialFrameGamma u A ∂probabilityHaar n) =
      ∫ A, specialFrameGamma g A * specialFrameSumSquares g A / (g A)^2 ∂probabilityHaar n := by
    apply integral_congr_ae
    exact ae_of_all _ fun A => by
      change specialFrameSumSquares g A * specialFrameGamma (smoothLog g hg) A = _
      rw [frameGamma_smoothLog_apply]
      simp only [div_eq_mul_inv]
      ring
  rw [hGamma] at hp
  change (-2 : ℝ) * (∫ A, g A * specialFrameGamma2 (smoothLog g hg) A ∂probabilityHaar n) = _ at hp
  rw [integral_Lg_Llogg g hg] at hp
  linarith

/-- Genuine spatial Fisher identity for actual positive smooth functions. -/
theorem spatialFisher_identity {n : ℕ} (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    spatialFisherVariation g =
      -2 * (∫ A, g A * specialFrameGamma2 (smoothLog g hg) A ∂probabilityHaar n) :=
  (fisherVariation_reduction g hg).trans (weightedGamma2_log_reduction g hg).symm

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherIdentity

import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogSobolev
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothExponential
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGradientBound
import ComputationalMathematics.Analysis.Probability.Herbst

/-!
# Actual smooth SO Herbst bound in the named Frobenius metric

This theorem combines the actual smooth entropy inequality
with the true exponential frame chain rule and the proved normalized frame
bound Gamma(f) <= L² for the literal Frobenius chordal Lipschitz premise.
Actual compact smooth exponential integrability discharges the existing Herbst
theorem's analytic hypotheses. No entropy/MGF/concentration profile is supplied.
Both signs of the real tilt are retained; n>=3 is explicit for the positive rate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff Manifold BigOperators NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothHerbst
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo OrthogonalFrameGradientBound
  OrthogonalSmoothExponential OrthogonalSmoothLogSobolev OrthogonalHaarIntegrationByParts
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

/-- All actual smooth exponential tilts are Haar integrable by actual compactness. -/
theorem integrable_exp_smooth {n : ℕ} (f : SmoothFunctions n) (t : ℝ) :
    Integrable (fun A => Real.exp (t * f A)) (probabilityHaar n) :=
  special_smooth_integrable (smoothExp (t • f))

/-- The actual geometric entropy inequality for the actual exponential tilt,
with the exact named Frobenius chordal Lipschitz premise and normalization. -/
theorem entropy_exp_le {n : ℕ} (hn : 3 ≤ n) (f : SmoothFunctions n) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (fun A => Real.exp (t * f A)) ≤
      (2 * (L : ℝ)^2 / ((n : ℝ)-2)) * t^2 * mgf f (probabilityHaar n) t := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ 2 / ((n : ℝ)-2) := div_nonneg (by norm_num) (by linarith)
  have hlsi := positive_smooth_entropy_le_fisher hn (smoothExp (t • f))
    (smoothExp_pos (t • f))
  have hI : Integrable (fun A => t^2 * Real.exp (t * f A) * specialFrameGamma f A)
      (probabilityHaar n) :=
    special_smooth_integrable ((t^2 : ℝ) • smoothExp (t • f) * specialFrameGamma f)
  have hJ : Integrable (fun A => t^2 * Real.exp (t * f A) * (L : ℝ)^2)
      (probabilityHaar n) :=
    (special_smooth_integrable ((t^2 : ℝ) • smoothExp (t • f))).mul_const ((L : ℝ)^2)
  have hFisher :
      (∫ A, specialFrameGamma (smoothExp (t • f)) A / smoothExp (t • f) A
        ∂probabilityHaar n) ≤
      (t^2 * (L : ℝ)^2) * (∫ A, Real.exp (t * f A) ∂probabilityHaar n) := by
    calc
      _ = ∫ A, t^2 * Real.exp (t * f A) * specialFrameGamma f A ∂probabilityHaar n := by
        apply integral_congr_ae
        exact Eventually.of_forall (exponential_tilt_fisherDensity t f)
      _ ≤ ∫ A, t^2 * Real.exp (t * f A) * (L : ℝ)^2 ∂probabilityHaar n :=
        integral_mono hI hJ (fun A => mul_le_mul_of_nonneg_left
          (specialFrameGamma_le_sq f L hLip A)
          (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le))
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun A => by ring
  have h := hlsi.trans (mul_le_mul_of_nonneg_left hFisher hc)
  change NumStability.Probability.Herbst.entropy (probabilityHaar n)
    (fun A => Real.exp (t * f A)) ≤
    (2 / ((n : ℝ)-2)) * ((t^2 * (L : ℝ)^2) *
      (∫ A, Real.exp (t * f A) ∂probabilityHaar n)) at h
  calc
    _ ≤ _ := h
    _ = _ := by change _ = (2 * (L : ℝ)^2 / ((n : ℝ)-2)) * t^2 *
      (∫ A, Real.exp (t * f A) ∂probabilityHaar n); ring

/-- The existing analytic Herbst theorem is applied only after its entropy
and exponential-integrability hypotheses have been proved for actual SO. -/
theorem integral_exp_centered_le_pos {n : ℕ} (hn : 3 ≤ n) (f : SmoothFunctions n) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B)
    (t : ℝ) (ht : 0 < t) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp ((2 * (L : ℝ)^2 / ((n : ℝ)-2)) * t^2) :=
  NumStability.Probability.Herbst.integral_exp_centered_le_of_entropy (probabilityHaar n) f
    (integrable_exp_smooth f) (2 * (L : ℝ)^2 / ((n : ℝ)-2))
    (fun s _hs => entropy_exp_le hn f L hLip s) t ht

/-- Both signs of the real tilt follow from the same actual smooth estimate;
the metric premise remains the literal Frobenius chordal distance. -/
theorem integral_exp_centered_le {n : ℕ} (hn : 3 ≤ n) (f : SmoothFunctions n) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp ((2 * (L : ℝ)^2 / ((n : ℝ)-2)) * t^2) := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hLipneg : ∀ A B, |(-f) A - (-f) B| ≤ (L : ℝ) * frobeniusDistance n A B := by
      intro A B
      change |-f A - -f B| ≤ _
      have he : -f A - -f B = -(f A - f B) := by ring
      rw [he, abs_neg]
      exact hLip A B
    have h := integral_exp_centered_le_pos hn (-f) L hLipneg (-t) (neg_pos.mpr ht)
    have heq : (fun A => Real.exp ((-t) * ((-f) A - ∫ B, (-f) B ∂probabilityHaar n))) =
        (fun A => Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n))) := by
      funext A
      congr 1
      simp only [ContMDiffMap.coe_neg, Pi.neg_apply, integral_neg]
      ring
    rw [heq] at h
    simpa only [neg_sq] using h
  · subst t
    simp
  · exact integral_exp_centered_le_pos hn f L hLip t ht

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothHerbst

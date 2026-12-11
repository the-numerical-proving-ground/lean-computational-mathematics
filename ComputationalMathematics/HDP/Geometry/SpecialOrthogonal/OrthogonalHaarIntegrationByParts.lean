import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameScalarCalculus
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewExponentialFlow
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarTranslations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Haar integration by parts for canonical invariant scalar derivatives

The genuine exponential orbit is smooth for the chosen SO atlas. Its actual
tangent derivative equals the existing canonical invariant frame, so the scalar
chain rule identifies its derivative with the scalar frame derivative.

Compactness bounds that smooth derivative globally. Dominated differentiation
under the actual Haar integral and right-translation invariance give zero mean
derivative. The actual Leibniz rule then gives integration by parts in every
natural dimension.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Manifold Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalSmoothGroup
  OrthogonalSmoothInclusion OrthogonalTangentKernel OrthogonalTangentFrame
  OrthogonalFrameScalarCalculus OrthogonalLieBracket SkewExponentialFlow
  HaarTranslations Frobenius

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- Real square matrices with the Frobenius norm as a normed algebra over `ℚ`, by restriction of
scalars. -/
local instance matrixRatNormedAlgebra (n : ℕ) : NormedAlgebra ℚ (Mat n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  specialLieGroup n
local instance specialOne (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) 1 (SpecialOrthogonal n) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the special orthogonal group. -/
local instance specialTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (SpecialOrthogonal n)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (SpecialOrthogonal n)).toTopologicalSpace
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- Smoothness of the actual power-series exponential, composed with tK. -/
theorem flowMatrix_contDiff {n : ℕ} (K : Skew n) : ContDiff ℝ ∞ (flowMatrix K) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : Mat n → Mat n) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Mat n → Mat n) univ from
      fun X _ => NormedSpace.exp_analytic X).contDiff
  exact he.comp (contDiff_id.smul contDiff_const)

/-- The genuine exponential curve is smooth into the actual chosen SO atlas. -/
theorem specialFlow_contMDiff {n : ℕ} (K : Skew n) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, Skew n)) ∞ (specialFlow K) := by
  apply (contMDiff_special_iff (specialFlow K)).mpr
  exact (flowMatrix_contDiff K).contMDiff

/-- Right translation of the initial point by the genuine exponential curve. -/
abbrev specialOrbit {n : ℕ} (K : Skew n) (A : SpecialOrthogonal n) (t : ℝ) :
    SpecialOrthogonal n := A * specialFlow K t

@[simp] theorem specialOrbit_zero {n : ℕ} (K : Skew n) (A : SpecialOrthogonal n) :
    specialOrbit K A 0 = A := by simp [specialOrbit]

theorem specialOrbit_contMDiff {n : ℕ} (K : Skew n) (A : SpecialOrthogonal n) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, Skew n)) ∞ (specialOrbit K A) :=
  contMDiff_const.mul (specialFlow_contMDiff K)

/-- The actual tangent derivative of the orbit equals the existing builtin
canonical invariant frame, without any selected-chart derivative assumption. -/
theorem specialOrbit_mfderiv_one {n : ℕ} (K : Skew n) (A : SpecialOrthogonal n) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ, Skew n)) (specialOrbit K A) t (1 : ℝ) =
      specialFrame K (specialOrbit K A t) := by
  have hc := ((specialOrbit_contMDiff K A) t).mdifferentiableAt (by simp)
  have hj := ((contMDiff_special_val n) (specialOrbit K A t)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply t hj hc (1 : ℝ)
  have hamb : mfderiv 𝓘(ℝ) (𝓘(ℝ, Mat n))
      ((Subtype.val : SpecialOrthogonal n → Mat n) ∘ specialOrbit K A) t (1 : ℝ) =
        (A : Mat n) * (flowMatrix K t * K.val) := by
    rw [mfderiv_eq_fderiv]
    change deriv (fun s => (A : Mat n) * flowMatrix K s) t = _
    exact (left_mul_flow_hasDerivAt K (A : Mat n) t).deriv
  apply special_mfderiv_val_injective (specialOrbit K A t)
  change specialDerivative (specialOrbit K A t)
      (mfderiv 𝓘(ℝ) (𝓘(ℝ, Skew n)) (specialOrbit K A) t (1 : ℝ)) =
    specialDerivative (specialOrbit K A t) (specialFrame K (specialOrbit K A t))
  rw [specialFrame_image]
  calc
    _ = mfderiv 𝓘(ℝ) (𝓘(ℝ, Mat n))
        ((Subtype.val : SpecialOrthogonal n → Mat n) ∘ specialOrbit K A) t (1 : ℝ) := hchain.symm
    _ = (A : Mat n) * (flowMatrix K t * K.val) := hamb
    _ = (specialOrbit K A t : Mat n) * K.val := by
      change (A : Mat n) * (flowMatrix K t * K.val) =
        ((A : Mat n) * flowMatrix K t) * K.val
      rw [Matrix.mul_assoc]

/-- The true scalar derivative along the actual exponential orbit is the
existing scalar derivative in the canonical invariant frame. -/
theorem specialOrbit_scalar_hasDerivAt {n : ℕ} (K : Skew n)
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) (t : ℝ) :
    HasDerivAt (fun s => f (specialOrbit K A s))
      (specialFrameDeriv K f (specialOrbit K A t)) t := by
  have hc := ((specialOrbit_contMDiff K A) t).mdifferentiableAt (by simp)
  have hf := (f.contMDiff (specialOrbit K A t)).mdifferentiableAt (by simp)
  have hh := (hf.hasMFDerivAt.comp t hc.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => f (specialOrbit K A s))
    ((modelDerivative (E := Skew n) (F := ℝ) f (specialOrbit K A t))
      (mfderiv 𝓘(ℝ) (𝓘(ℝ, Skew n)) (specialOrbit K A) t (1 : ℝ))) t at hh
  rw [specialOrbit_mfderiv_one] at hh
  exact hh

/-- Genuine smooth functions on compact SO are integrable for its actual Haar law. -/
theorem special_smooth_integrable {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞) :
    Integrable f (probabilityHaar n) :=
  f.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Actual Haar integration kills the genuine canonical invariant derivative. -/
theorem integral_specialFrameDeriv_eq_zero {n : ℕ} (K : Skew n)
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞) :
    (∫ A, specialFrameDeriv K f A ∂probabilityHaar n) = 0 := by
  let μ := probabilityHaar n
  have hfint : Integrable f μ := special_smooth_integrable f
  have hXint : Integrable (specialFrameDeriv K f) μ := special_smooth_integrable _
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (specialFrameDeriv K f).contMDiff.continuous.continuousOn
  have hmeas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun A : SpecialOrthogonal n => f (specialOrbit K A t)) μ :=
    Eventually.of_forall fun t =>
      (f.contMDiff.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t A => f (specialOrbit K A t))
    (F' := fun t A => specialFrameDeriv K f (specialOrbit K A t))
    (bound := fun _ => C) (s := univ) (x₀ := (0 : ℝ))
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 0) hmeas
    (by simpa only [specialOrbit_zero] using hfint)
    (by simpa only [specialOrbit_zero] using hXint.aestronglyMeasurable)
    (Eventually.of_forall fun A t _ => hC (specialOrbit K A t) (mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun A t _ => specialOrbit_scalar_hasDerivAt K f A t)
  have hconst : (fun t : ℝ => ∫ A, f (specialOrbit K A t) ∂μ) =
      fun _ => ∫ A, f A ∂μ := by
    funext t
    exact integral_right_translate n (specialFlow K t) f
  have hd := hdiff.2
  rw [hconst] at hd
  have heq := hd.unique (hasDerivAt_const (x := (0 : ℝ)) (c := (∫ A, f A ∂μ)))
  simpa only [specialOrbit_zero] using heq

/-- Haar integration by parts for the actual canonical invariant scalar derivative. -/
theorem integral_mul_specialFrameDeriv_eq_neg {n : ℕ} (K : Skew n)
    (f g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞) :
    (∫ A, f A * specialFrameDeriv K g A ∂probabilityHaar n) =
      -(∫ A, g A * specialFrameDeriv K f A ∂probabilityHaar n) := by
  have h := integral_specialFrameDeriv_eq_zero K (f * g)
  rw [specialFrameDeriv_mul] at h
  change (∫ A, f A * specialFrameDeriv K g A +
    specialFrameDeriv K f A * g A ∂probabilityHaar n) = 0 at h
  have hfg : Integrable (fun A => f A * specialFrameDeriv K g A) (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using!
      special_smooth_integrable (f * specialFrameDeriv K g)
  have hgf : Integrable (fun A => specialFrameDeriv K f A * g A) (probabilityHaar n) := by
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using!
      special_smooth_integrable (specialFrameDeriv K f * g)
  rw [integral_add hfg hgf] at h
  have hcomm : (∫ A, specialFrameDeriv K f A * g A ∂probabilityHaar n) =
      ∫ A, g A * specialFrameDeriv K f A ∂probabilityHaar n :=
    integral_congr_ae (Eventually.of_forall fun A => mul_comm _ _)
  rw [hcomm] at h
  exact eq_neg_of_add_eq_zero_left h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts

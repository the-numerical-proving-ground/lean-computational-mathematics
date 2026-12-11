import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelRange
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelConvolution
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts

/-!
# Actual smooth polynomial convolution and invariant scalar differentiation

The polynomial-range theorem gives a smooth polynomial representative of the
literal convolution, whose underlying function is determined by that integral.
Exponential orbit derivatives and compact domination justify differentiation
under Haar integration and prove commutation with the canonical scalar frame
action.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelSmoothing
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialKernelProbability OrthogonalPolynomialKernelRange
  OrthogonalPolynomialKernelConvolution OrthogonalHaarIntegrationByParts OrthogonalFrameScalarCalculus
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- An actual degree-bounded smooth polynomial representative of the actual convolution. -/
def smoothing (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) : SmoothFunctions n :=
  Classical.choose (exists_smooth_polynomial_convolution n m f)

theorem smoothing_mem_polynomialSpace (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    smoothing n m f ∈ polynomialSpace n m :=
  (Classical.choose_spec (exists_smooth_polynomial_convolution n m f)).1

theorem smoothing_apply (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) (A : SpecialOrthogonal n) :
    smoothing n m f A = ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n :=
  (Classical.choose_spec (exists_smooth_polynomial_convolution n m f)).2 A

theorem smoothToContinuous_smoothing_eq_convolution (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    smoothToContinuous n (smoothing n m f) = leftConvolution n m f := by
  ext A
  exact (smoothing_apply n m f A).trans (leftConvolution_apply n m f A).symm

theorem smoothing_tendstoUniformly (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    TendstoUniformly (fun m A => smoothing n m f A) f atTop := by
  simpa only [smoothing_apply] using leftConvolution_tendstoUniformly n f

/-- The actual weighted orbit differentiates to the actual scalar frame derivative. -/
theorem weightedOrbit_hasDerivAt (n m : ℕ) (K : Skew n) (f : SmoothFunctions n)
    (A B : SpecialOrthogonal n) (t : ℝ) :
    HasDerivAt (fun s => normalizedSeed n m B * f (B * specialOrbit K A s))
      (normalizedSeed n m B * specialFrameDeriv K f (B * specialOrbit K A t)) t := by
  have h := (specialOrbit_scalar_hasDerivAt K f (B * A) t).const_mul (normalizedSeed n m B)
  simpa only [specialOrbit, mul_assoc] using h

/-- Genuine differentiation under the actual Haar integral follows from compact domination. -/
theorem convolution_orbit_hasDerivAt (n m : ℕ) (K : Skew n) (f : SmoothFunctions n)
    (A : SpecialOrthogonal n) :
    HasDerivAt
      (fun t : ℝ => ∫ B, normalizedSeed n m B * f (B * specialOrbit K A t) ∂probabilityHaar n)
      (∫ B, normalizedSeed n m B * specialFrameDeriv K f (B * A) ∂probabilityHaar n) 0 := by
  let μ := probabilityHaar n
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (specialFrameDeriv K f).contMDiff.continuous.continuousOn
  have hk : Integrable (fun B => normalizedSeed n m B) μ :=
    (normalizedSeed n m).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint (g : SmoothFunctions n) (D : SpecialOrthogonal n) :
      Integrable (fun B => normalizedSeed n m B * g (B * D)) μ :=
    ((normalizedSeed n m).contMDiff.continuous.mul
      (g.contMDiff.continuous.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmeas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun B => normalizedSeed n m B * f (B * specialOrbit K A t)) μ :=
    Eventually.of_forall fun t => (hint f (specialOrbit K A t)).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t B => normalizedSeed n m B * f (B * specialOrbit K A t))
    (F' := fun t B => normalizedSeed n m B * specialFrameDeriv K f (B * specialOrbit K A t))
    (bound := fun B => normalizedSeed n m B * C) (s := univ) (x₀ := (0 : ℝ))
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 0) hmeas
    (by simpa only [specialOrbit_zero] using hint f A)
    (by simpa only [specialOrbit_zero] using (hint (specialFrameDeriv K f) A).aestronglyMeasurable)
    (Eventually.of_forall fun B t _ => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalizedSeed_nonneg n m B)]
      exact mul_le_mul_of_nonneg_left (hC (B * specialOrbit K A t) (mem_univ _))
        (normalizedSeed_nonneg n m B))
    (hk.mul_const C)
    (Eventually.of_forall fun B t _ => weightedOrbit_hasDerivAt n m K f A B t)
  simpa only [specialOrbit_zero] using hdiff.2

/-- The actual chosen smooth output differentiates to the literal convolution of X_K f. -/
theorem smoothing_specialFrameDeriv_apply (n m : ℕ) (K : Skew n) (f : SmoothFunctions n)
    (A : SpecialOrthogonal n) :
    specialFrameDeriv K (smoothing n m (smoothToContinuous n f)) A =
      ∫ B, normalizedSeed n m B * specialFrameDeriv K f (B * A) ∂probabilityHaar n := by
  let g := smoothing n m (smoothToContinuous n f)
  have horbit : (fun t : ℝ => g (specialOrbit K A t)) =
      (fun t : ℝ => ∫ B, normalizedSeed n m B * f (B * specialOrbit K A t) ∂probabilityHaar n) := by
    funext t
    exact smoothing_apply n m (smoothToContinuous n f) (specialOrbit K A t)
  have hleft := specialOrbit_scalar_hasDerivAt K g A 0
  rw [horbit] at hleft
  have heq := hleft.unique (convolution_orbit_hasDerivAt n m K f A)
  simpa only [specialOrbit_zero] using heq

/-- Equality of the genuine bundled smooth functions, not an assumed generator law. -/
theorem smoothing_commutes_specialFrameDeriv (n m : ℕ) (K : Skew n) (f : SmoothFunctions n) :
    specialFrameDeriv K (smoothing n m (smoothToContinuous n f)) =
      smoothing n m (smoothToContinuous n (specialFrameDeriv K f)) := by
  apply ContMDiffMap.ext
  intro A
  exact (smoothing_specialFrameDeriv_apply n m K f A).trans
    (smoothing_apply n m (smoothToContinuous n (specialFrameDeriv K f)) A).symm

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelSmoothing

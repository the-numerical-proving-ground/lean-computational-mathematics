import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGraphApproximation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPositivePolynomialHeat

/-!
# Genuine positive polynomial approximation of the frame energy

The actual smoothing commutes with each genuine frame derivative. Its original
continuous-function norm convergence therefore also holds for every such
first derivative and the finite sum of their squares defining Gamma.
Actual normalized nonnegative kernels preserve every pointwise lower bound.
This yields positive polynomial approximants with simultaneous convergence of
function and Gamma, without a Sobolev or concentration profile assumption.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGammaApproximation
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialKernelProbability
  OrthogonalPolynomialKernelSmoothing OrthogonalFrameScalarCalculus
  OrthogonalPolynomialKernelGraphApproximation OrthogonalFrameGammaTwo
  OrthogonalPositivePolynomialHeat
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


/-- Actual first frame derivatives converge in the original C(SO) norm. -/
theorem frameDeriv_smoothing_continuous_tendsto (n : ℕ) (K : Skew n)
    (f : SmoothFunctions n) :
    Tendsto (fun m : ℕ => smoothToContinuous n
      (specialFrameDeriv K (smoothing n m (smoothToContinuous n f))))
      atTop (𝓝 (smoothToContinuous n (specialFrameDeriv K f))) := by
  simpa only [smoothing_commutes_specialFrameDeriv] using
    smoothing_continuous_tendsto n (specialFrameDeriv K f)

/-- Actual Gamma values converge in the same original continuous-function norm. -/
theorem gamma_smoothing_continuous_tendsto (n : ℕ) (f : SmoothFunctions n) :
    Tendsto (fun m : ℕ => smoothToContinuous n
      (specialFrameGamma (smoothing n m (smoothToContinuous n f))))
      atTop (𝓝 (smoothToContinuous n (specialFrameGamma f))) := by
  classical
  have h (i : SkewOrthonormalBasis.UpperPair n) :=
    frameDeriv_smoothing_continuous_tendsto n (SkewOrthonormalBasis.basis n i) f
  simpa only [specialFrameGamma, map_sum, map_mul] using
    (tendsto_finsetSum Finset.univ (fun i _ => (h i).mul (h i)))

/-- The literal nonnegative probability kernel preserves any real lower bound. -/
theorem smoothing_lower_bound (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ))
    (a : ℝ) (ha : ∀ A, a ≤ f A) (A : SpecialOrthogonal n) :
    a ≤ smoothing n m f A := by
  have hk : Integrable (fun B => normalizedSeed n m B) (probabilityHaar n) :=
    (normalizedSeed n m).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod : Integrable (fun B => normalizedSeed n m B * f (B * A))
      (probabilityHaar n) :=
    ((normalizedSeed n m).contMDiff.continuous.mul
      (f.continuous.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    a = ∫ B, normalizedSeed n m B * a ∂probabilityHaar n := by
      rw [integral_mul_const, integral_normalizedSeed, one_mul]
    _ ≤ ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n :=
      integral_mono (hk.mul_const a) hprod (fun B =>
        mul_le_mul_of_nonneg_left (ha (B * A)) (normalizedSeed_nonneg n m B))
    _ = smoothing n m f A := (smoothing_apply n m f A).symm

/-- Every strictly positive smooth input has strictly positive actual polynomial smoothings. -/
theorem smoothing_pos (n m : ℕ) (f : SmoothFunctions n) (hf : ∀ A, 0 < f A)
    (A : SpecialOrthogonal n) : 0 < smoothing n m (smoothToContinuous n f) A := by
  obtain ⟨a, ha, hlow⟩ := smooth_positive_lower_bound f hf
  exact lt_of_lt_of_le ha (smoothing_lower_bound n m (smoothToContinuous n f) a hlow A)

/-- Genuine positive polynomials approximate both a smooth function and its actual Gamma. -/
theorem exists_positive_polynomial_gamma_approximation (n : ℕ) (f : SmoothFunctions n)
    (hf : ∀ A, 0 < f A) :
    ∃ g : ℕ → SmoothFunctions n,
      (∀ m, g m ∈ polynomialSpace n m) ∧
      (∀ m A, 0 < g m A) ∧
      Tendsto (fun m => smoothToContinuous n (g m)) atTop (𝓝 (smoothToContinuous n f)) ∧
      Tendsto (fun m => smoothToContinuous n (specialFrameGamma (g m))) atTop
        (𝓝 (smoothToContinuous n (specialFrameGamma f))) := by
  refine ⟨fun m => smoothing n m (smoothToContinuous n f), ?_, ?_, ?_, ?_⟩
  · intro m
    exact smoothing_mem_polynomialSpace n m (smoothToContinuous n f)
  · intro m A
    exact smoothing_pos n m f hf A
  · exact smoothing_continuous_tendsto n f
  · exact gamma_smoothing_continuous_tendsto n f

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGammaApproximation

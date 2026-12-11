import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelLipschitz
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelSmoothing
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGradientBound

/-!
# Polynomial approximation of every chordal Lipschitz observable

The named Frobenius metric induces exactly the original group topology.
Thus the literal chordal Lipschitz inequality makes an arbitrary real function
continuous. Actual normalized-kernel smoothing supplies true polynomials,
retains that same constant and converges uniformly, including zero-dimensional
and singleton groups. No smoothness, boundedness or concentration profile is
assumed for the original observable.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalPolynomialApproximation
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelProbability OrthogonalPolynomialKernelConvolution FrobeniusMultiplication
  OrthogonalPolynomialKernelLipschitz OrthogonalPolynomialKernelSmoothing
  OrthogonalFrameGradientBound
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


/-- The actual Frobenius Lipschitz condition implies continuity for the original topology. -/
theorem chordal_lipschitz_continuous {n : ℕ} (f : SpecialOrthogonal n → ℝ)
    (L : ℝ≥0) (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro A
  have he : Continuous (entries n) := (entries_isEmbedding n).continuous
  have hD : Filter.Tendsto (fun B : SpecialOrthogonal n => frobeniusDistance n B A)
      (𝓝 A) (𝓝 (0 : ℝ)) := by
    change Filter.Tendsto (fun B => dist (entries n B) (entries n A)) (𝓝 A) (𝓝 (0 : ℝ))
    have hE : Filter.Tendsto (entries n) (𝓝 A) (𝓝 (entries n A)) := he.tendsto A
    have hC : Filter.Tendsto (fun _ : SpecialOrthogonal n => entries n A)
        (𝓝 A) (𝓝 (entries n A)) := tendsto_const_nhds
    simpa only [dist_self] using hE.dist hC
  have hB : Filter.Tendsto (fun B : SpecialOrthogonal n => (L : ℝ) * frobeniusDistance n B A)
      (𝓝 A) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hD.const_mul (L : ℝ)
  have hs : Filter.Tendsto (fun B : SpecialOrthogonal n => ‖f B - f A‖) (𝓝 A) (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun B => norm_nonneg (f B - f A))
      (fun B => by simpa only [Real.norm_eq_abs] using hLip B A) hB
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hs

/-- Bundle the original function with its proved continuity, without changing its values. -/
def chordalContinuousMap {n : ℕ} (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) :
    C(SpecialOrthogonal n, ℝ) := ⟨f, chordal_lipschitz_continuous f L hLip⟩

/-- The actual smooth polynomial output retains the same intrinsic chordal constant. -/
theorem smoothing_chordal_lipschitz {n : ℕ} (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B)
    (m : ℕ) (A B : SpecialOrthogonal n) :
    |smoothing n m (chordalContinuousMap f L hLip) A -
      smoothing n m (chordalContinuousMap f L hLip) B| ≤
        (L : ℝ) * frobeniusDistance n A B := by
  let F := chordalContinuousMap f L hLip
  have h : ∀ A B : SpecialOrthogonal n, |F A - F B| ≤
      (L : ℝ) * ‖A.val - B.val‖ := by
    intro A B
    simpa only [frobeniusDistance_eq_norm_sub] using! hLip A B
  have hc := leftConvolution_chordal_lipschitz m F L h A B
  have heq (D : SpecialOrthogonal n) : smoothing n m F D = leftConvolution n m F D :=
    congrArg (fun g : C(SpecialOrthogonal n, ℝ) => g D)
      (smoothToContinuous_smoothing_eq_convolution n m F)
  rw [← heq A, ← heq B] at hc
  simpa only [frobeniusDistance_eq_norm_sub] using hc

/-- Every intrinsic chordal Lipschitz function has actual polynomial approximants
with the same constant and the actual uniform limit, without assuming smoothness. -/
theorem exists_polynomial_chordal_approximation {n : ℕ} (f : SpecialOrthogonal n → ℝ)
    (L : ℝ≥0) (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) :
    ∃ g : ℕ → SmoothFunctions n,
      (∀ m, g m ∈ polynomialSpace n m) ∧
      (∀ m A B, |g m A - g m B| ≤ (L : ℝ) * frobeniusDistance n A B) ∧
      TendstoUniformly (fun m A => g m A) f Filter.atTop := by
  refine ⟨fun m => smoothing n m (chordalContinuousMap f L hLip), ?_, ?_, ?_⟩
  · intro m
    exact smoothing_mem_polynomialSpace n m (chordalContinuousMap f L hLip)
  · intro m A B
    exact smoothing_chordal_lipschitz f L hLip m A B
  · exact smoothing_tendstoUniformly n (chordalContinuousMap f L hLip)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalPolynomialApproximation

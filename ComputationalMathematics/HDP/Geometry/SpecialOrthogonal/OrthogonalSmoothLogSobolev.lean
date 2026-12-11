import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothingFisherConvergence
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialLogSobolev

/-!
# Transfer of the actual polynomial log-Sobolev inequality to smooth functions

Positive kernel polynomial approximants satisfy the actual polynomial
inequality. Their entropy and Fisher integrals converge, so closedness of the
real order transfers that inequality to the positive smooth function, with
the same coefficient and the original Haar probability.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogSobolev
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialKernelSmoothing OrthogonalFrameGammaTwo
  OrthogonalPolynomialKernelGammaApproximation OrthogonalSmoothingFisherConvergence
  OrthogonalPolynomialLogSobolev
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- Actual smooth LSI, with the literal Haar probability entropy and actual frame Fisher integral. -/
theorem positive_smooth_entropy_le_fisher {n : ℕ} (hn : 3 ≤ n)
    (g : SmoothFunctions n) (hg : ∀ A, 0 < g A) :
    NumStability.Probability.Herbst.entropy (probabilityHaar n) g ≤
      (2 / ((n : ℝ) - 2)) * (∫ A, specialFrameGamma g A / g A ∂probabilityHaar n) := by
  have hp (m : ℕ) :
      NumStability.Probability.Herbst.entropy (probabilityHaar n)
          (smoothing n m (smoothToContinuous n g)) ≤
        (2 / ((n : ℝ) - 2)) * (∫ A,
          specialFrameGamma (smoothing n m (smoothToContinuous n g)) A /
            smoothing n m (smoothToContinuous n g) A ∂probabilityHaar n) := by
    let f : polynomialSpace n m :=
      ⟨smoothing n m (smoothToContinuous n g), smoothing_mem_polynomialSpace n m (smoothToContinuous n g)⟩
    exact positive_polynomial_entropy_le_fisher hn f (smoothing_pos n m g hg)
  exact le_of_tendsto_of_tendsto' (entropy_smoothing_tendsto g)
    ((fisher_smoothing_integral_tendsto g hg).const_mul (2 / ((n : ℝ) - 2))) hp

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogSobolev

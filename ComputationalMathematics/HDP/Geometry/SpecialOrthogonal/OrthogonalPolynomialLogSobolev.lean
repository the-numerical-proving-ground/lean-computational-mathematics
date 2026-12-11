import ComputationalMathematics.Analysis.Probability.EntropyDissipationComparison
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyEvolution
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyLimit
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTimeFisher
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherCurvature

/-!
# Actual positive-polynomial entropy inequality on SO

This theorem discharges the scalar comparison hypotheses using the actual
polynomial heat trajectory, existing literal Herbst.entropy, actual Fisher
integral, its genuine time derivative, actual spatial Fisher variation bound,
and the actual entropy limit. No heat/entropy/Fisher/convergence profile is
assumed in the concrete theorem. Its positive curvature rate requires n≥3;
upstream geometric and analytic parents retain all natural dimensions.
The original polynomial-space sup norm and actual Haar measure remain unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialLogSobolev
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalPolynomialFunctions OrthogonalPolynomialHeatCompatibility
  OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo OrthogonalPositivePolynomialHeat
  OrthogonalPolynomialEntropyEvolution OrthogonalPolynomialEntropyLimit
  OrthogonalPolynomialTimeFisher OrthogonalSpatialFisherIdentity OrthogonalSpatialFisherCurvature
  NumStability.Probability.EntropyDissipationComparison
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
/-- The supremum norm on a subspace of smooth real functions on the special orthogonal
group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- A subspace of smooth real functions on the special orthogonal group as a real normed
space under the supremum norm. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- Continuous linear endomorphisms of a subspace of smooth functions as a normed algebra
over `ℚ`, by restriction of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- The actual entropy inequality for genuine strictly positive polynomial
functions. Every heat, entropy, Fisher, curvature, and limit hypothesis of the
generic scalar argument is proved for the actual functions, not supplied by
the caller. The coefficient uses the actual normalized Frobenius frame. -/
theorem positive_polynomial_entropy_le_fisher {n d : ℕ} (hn : 3 ≤ n)
    (f : polynomialSpace n d) (hf : ∀ A, 0 < f.val A) :
    NumStability.Probability.Herbst.entropy (probabilityHaar n) f.val ≤
      (2 / ((n : ℝ) - 2)) *
        (∫ A, specialFrameGamma f.val A / f.val A ∂probabilityHaar n) := by
  let c : ℝ := 2 * (((n : ℝ) - 2) / 4)
  have hc : 0 < c := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [c]
    linarith
  have h := entropy_le_fisher_div
    (fun t => NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (polynomialFlow n d t f).val)
    (polynomialFisher f)
    (fun t => spatialFisherVariation (polynomialFlow n d t f).val) c hc
    (fun t ht => positive_polynomialFlow_entropy_hasDerivAt f hf t ht)
    (fun t ht => polynomialFlow_fisher_hasDerivAt_of_positive_initial f hf t ht)
    (fun t ht => by
      have hbound := spatialFisherVariation_le (polynomialFlow n d t f).val
        (polynomialFlow_pos f hf t ht)
      simpa only [c, polynomialFisher, neg_mul, mul_assoc] using hbound)
    (fun t ht => fisher_integral_nonneg (polynomialFlow n d t f).val
      (polynomialFlow_pos f hf t ht))
    (polynomialFlow_entropy_tendsto_zero f)
  have hzero : polynomialFlow n d 0 f = f :=
    exponentialFlow_zero (polynomialSpace n d) (polynomialStable n d) f
  dsimp only [polynomialFisher] at h
  rw [hzero] at h
  calc
    NumStability.Probability.Herbst.entropy (probabilityHaar n) f.val ≤
        (∫ A, specialFrameGamma f.val A / f.val A ∂probabilityHaar n) / c := h
    _ = _ := by
      have hcform : c = ((n : ℝ) - 2) / 2 := by dsimp only [c]; ring
      rw [hcform, div_div_eq_mul_div]
      ring

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialLogSobolev

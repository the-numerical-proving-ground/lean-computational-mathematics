import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelFunctions
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts

/-!
# Normalized polynomial densities against actual Haar probability

Every power of the actual positive seed is integrable. Its actual Haar integral
is bounded below by (1/2)^m and is strictly positive in every finite dimension.
Dividing by this actual integral gives a nonnegative smooth polynomial of degree
at most m with actual Haar integral one. No approximation or concentration
property is asserted here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelProbability
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelFunctions OrthogonalHaarIntegrationByParts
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

/-- The Haar integral of `smoothSeed n ^ m`. -/
def normalizingConstant (n m : ℕ) : ℝ := ∫ A, (smoothSeed n ^ m) A ∂probabilityHaar n

theorem smoothSeed_pow_integrable (n m : ℕ) :
    Integrable (fun A => (smoothSeed n ^ m) A) (probabilityHaar n) :=
  special_smooth_integrable (smoothSeed n ^ m)

theorem normalizingConstant_ge (n m : ℕ) :
    ((1 : ℝ) / 2) ^ m ≤ normalizingConstant n m := by
  calc
    ((1 : ℝ) / 2) ^ m = ∫ _ : SpecialOrthogonal n, ((1 : ℝ) / 2) ^ m ∂probabilityHaar n := by simp
    _ ≤ normalizingConstant n m := integral_mono (integrable_const _) (smoothSeed_pow_integrable n m)
      (fun A => (smoothSeed_pow_bounds m A).1)

theorem normalizingConstant_pos (n m : ℕ) : 0 < normalizingConstant n m :=
  lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m) (normalizingConstant_ge n m)

/-- The power `smoothSeed n ^ m` divided by its Haar integral. -/
def normalizedSeed (n m : ℕ) : SmoothFunctions n :=
  (normalizingConstant n m)⁻¹ • smoothSeed n ^ m

theorem normalizedSeed_mem_polynomialSpace (n m : ℕ) :
    normalizedSeed n m ∈ polynomialSpace n m :=
  (polynomialSpace n m).smul_mem _ (smoothSeed_pow_mem_polynomialSpace n m)

theorem normalizedSeed_nonneg (n m : ℕ) (A : SpecialOrthogonal n) :
    0 ≤ normalizedSeed n m A := by
  change 0 ≤ (normalizingConstant n m)⁻¹ * (smoothSeed n ^ m) A
  apply mul_nonneg (inv_nonneg.mpr (normalizingConstant_pos n m).le)
  exact (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m).trans (smoothSeed_pow_bounds m A).1

theorem integral_normalizedSeed (n m : ℕ) :
    (∫ A, normalizedSeed n m A ∂probabilityHaar n) = 1 := by
  change (∫ A, (normalizingConstant n m)⁻¹ * (smoothSeed n ^ m) A ∂probabilityHaar n) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (normalizingConstant_pos n m))

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelProbability

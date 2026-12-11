import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogarithm
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation

/-!
# Spatial logarithm calculus for the actual invariant-frame operator

Strict positivity of the smooth function is explicit. Scalar log/inverse
derivatives, product Leibniz and finite sums give the logarithm formulas for
the actual frame sum of squares, Gamma and polarized cross-Gamma.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialLogCalculus
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalSmoothLogarithm OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo
  OrthogonalPolynomialHeatInterpolation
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

private theorem frameSumSquares_apply {n : ℕ} (g : SmoothFunctions n) (A : SpecialOrthogonal n) :
    specialFrameSumSquares g A = ∑ i : SkewOrthonormalBasis.UpperPair n,
      specialFrameDeriv (SkewOrthonormalBasis.basis n i)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n i) g) A :=
  smooth_sum_apply _ A

/-- Bundled genuine logarithm derivative, expressed using the actual smooth reciprocal. -/
theorem frameDeriv_smoothLog {n : ℕ} (K : Skew n) (g : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) :
    specialFrameDeriv K (smoothLog g hg) = smoothInv g hg * specialFrameDeriv K g := by
  apply ContMDiffMap.ext
  intro A
  rw [specialFrameDeriv_smoothLog_apply]
  change specialFrameDeriv K g A / g A = (g A)⁻¹ * specialFrameDeriv K g A
  rw [div_eq_mul_inv, mul_comm]

/-- Actual mixed frame second derivatives of the logarithm, including the diagonal case. -/
theorem twiceFrameDeriv_smoothLog_apply {n : ℕ} (K L : Skew n) (g : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) (A : SpecialOrthogonal n) :
    specialFrameDeriv K (specialFrameDeriv L (smoothLog g hg)) A =
      specialFrameDeriv K (specialFrameDeriv L g) A / g A -
        specialFrameDeriv K g A * specialFrameDeriv L g A / (g A)^2 := by
  rw [frameDeriv_smoothLog, specialFrameDeriv_mul]
  change (g A)⁻¹ * specialFrameDeriv K (specialFrameDeriv L g) A +
      specialFrameDeriv K (smoothInv g hg) A * specialFrameDeriv L g A = _
  rw [specialFrameDeriv_smoothInv_apply]
  field_simp [ne_of_gt (hg A)]
  ring

/-- The actual frame operator satisfies the genuine logarithm chain formula. -/
theorem frameSumSquares_smoothLog_apply {n : ℕ} (g : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) (A : SpecialOrthogonal n) :
    specialFrameSumSquares (smoothLog g hg) A =
      specialFrameSumSquares g A / g A - specialFrameGamma g A / (g A)^2 := by
  classical
  rw [frameSumSquares_apply, frameSumSquares_apply, specialFrameGamma_apply]
  simp_rw [twiceFrameDeriv_smoothLog_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_div, pow_two]

/-- The actual Gamma transforms by the actual squared reciprocal. -/
theorem frameGamma_smoothLog_apply {n : ℕ} (g : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) (A : SpecialOrthogonal n) :
    specialFrameGamma (smoothLog g hg) A = specialFrameGamma g A / (g A)^2 := by
  classical
  rw [specialFrameGamma_apply, specialFrameGamma_apply]
  simp_rw [specialFrameDeriv_smoothLog_apply]
  simp only [div_pow, Finset.sum_div]

/-- Polarized actual Gamma with logarithm in its first argument. -/
theorem crossGamma_smoothLog_apply {n : ℕ} (g h : SmoothFunctions n)
    (hg : ∀ A, 0 < g A) (A : SpecialOrthogonal n) :
    crossGamma n (smoothLog g hg) h A = crossGamma n g h A / g A := by
  classical
  rw [crossGamma_apply, crossGamma_apply]
  simp only [smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  simp_rw [specialFrameDeriv_smoothLog_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [div_eq_mul_inv]
  ring

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialLogCalculus

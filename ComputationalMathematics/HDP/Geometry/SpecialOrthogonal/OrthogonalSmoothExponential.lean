import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Genuine smooth exponential tilts and their frame energy

The ordinary exponential chain rule along actual matrix exponential orbits
identifies the invariant frame derivative of a genuine bundled exponential.
Finite sums of the actual normalized frame squares give the exact energy and
Fisher-density identities for every real tilt and every finite dimension.
No entropy, Laplace transform or concentration inequality is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothExponential
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalFrameScalarCalculus OrthogonalHaarIntegrationByParts SkewExponentialFlow
  OrthogonalFrameGammaTwo
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n


/-- The literal real exponential of an actual smooth observable. -/
def smoothExp {n : ℕ} (f : SmoothFunctions n) : SmoothFunctions n :=
  ⟨fun A => Real.exp (f A), by
    intro A
    exact Real.contDiff_exp.contDiffAt.contMDiffAt.comp A (f.contMDiff A)⟩

/-- Every actual exponential tilt is strictly positive. -/
theorem smoothExp_pos {n : ℕ} (f : SmoothFunctions n) (A : SpecialOrthogonal n) :
    0 < smoothExp f A := Real.exp_pos (f A)

/-- The true invariant frame derivative, derived from its actual orbit derivative. -/
theorem specialFrameDeriv_smoothExp_apply {n : ℕ} (K : Skew n)
    (f : SmoothFunctions n) (A : SpecialOrthogonal n) :
    specialFrameDeriv K (smoothExp f) A = Real.exp (f A) * specialFrameDeriv K f A := by
  have ho := (specialOrbit_scalar_hasDerivAt K f A 0).exp
  have hs := specialOrbit_scalar_hasDerivAt K (smoothExp f) A 0
  have h := hs.unique ho
  simpa only [specialOrbit, specialFlow_zero, mul_one] using h

/-- Actual frame energy is quadratic under scalar multiplication. -/
theorem specialFrameGamma_smul_apply {n : ℕ} (t : ℝ) (f : SmoothFunctions n)
    (A : SpecialOrthogonal n) :
    specialFrameGamma (t • f) A = t ^ 2 * specialFrameGamma f A := by
  classical
  rw [specialFrameGamma_apply, specialFrameGamma_apply]
  simp only [specialFrameDeriv_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The genuine exponential chain rule determines the complete frame energy. -/
theorem specialFrameGamma_smoothExp_apply {n : ℕ} (f : SmoothFunctions n)
    (A : SpecialOrthogonal n) :
    specialFrameGamma (smoothExp f) A = Real.exp (f A) ^ 2 * specialFrameGamma f A := by
  classical
  rw [specialFrameGamma_apply, specialFrameGamma_apply]
  simp_rw [specialFrameDeriv_smoothExp_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The actual tilted Fisher density, including zero and negative tilts. -/
theorem exponential_tilt_fisherDensity {n : ℕ} (t : ℝ) (f : SmoothFunctions n)
    (A : SpecialOrthogonal n) :
    specialFrameGamma (smoothExp (t • f)) A / smoothExp (t • f) A =
      t ^ 2 * Real.exp (t * f A) * specialFrameGamma f A := by
  rw [specialFrameGamma_smoothExp_apply, specialFrameGamma_smul_apply]
  change Real.exp (t * f A) ^ 2 * (t ^ 2 * specialFrameGamma f A) / Real.exp (t * f A) = _
  field_simp [(Real.exp_pos (t * f A)).ne']

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothExponential

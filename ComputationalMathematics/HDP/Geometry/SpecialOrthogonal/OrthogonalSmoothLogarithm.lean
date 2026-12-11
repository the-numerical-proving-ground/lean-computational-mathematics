import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Actual smooth logarithms, reciprocals and invariant derivatives

A strictly positive actual smooth real function on SO has genuine bundled
smooth logarithm and reciprocal. The actual exponential-orbit scalar derivative
and the ordinary logarithm/inverse chain rules give their true invariant frame
derivatives. All dimensions are retained. Strict positivity is explicit; no
heat or generator law is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogarithm
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalFrameScalarCalculus OrthogonalHaarIntegrationByParts SkewExponentialFlow
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The logarithm of a positive smooth function, as a smooth function. -/
def smoothLog {n : ℕ} (f : SmoothFunctions n) (hf : ∀ A, 0 < f A) : SmoothFunctions n :=
  ⟨fun A => Real.log (f A), by
    intro A
    have hlog : ContDiffAt ℝ ∞ Real.log (f A) := Real.contDiffAt_log.mpr (ne_of_gt (hf A))
    exact hlog.contMDiffAt.comp A (f.contMDiff A)⟩

/-- The reciprocal of a positive smooth function, as a smooth function. -/
def smoothInv {n : ℕ} (f : SmoothFunctions n) (hf : ∀ A, 0 < f A) : SmoothFunctions n :=
  ⟨fun A => (f A)⁻¹, by
    intro A
    have hinv : ContDiffAt ℝ ∞ (Inv.inv : ℝ → ℝ) (f A) :=
      contDiffAt_inv ℝ (ne_of_gt (hf A))
    exact hinv.contMDiffAt.comp A (f.contMDiff A)⟩

theorem specialFrameDeriv_smoothLog_apply {n : ℕ} (K : Skew n)
    (f : SmoothFunctions n) (hf : ∀ A, 0 < f A) (A : SpecialOrthogonal n) :
    specialFrameDeriv K (smoothLog f hf) A = specialFrameDeriv K f A / f A := by
  have ho := specialOrbit_scalar_hasDerivAt K f A 0
  have hlog := ho.log (by
    simpa only [specialOrbit, specialFlow_zero, mul_one] using (ne_of_gt (hf A)))
  have hs := specialOrbit_scalar_hasDerivAt K (smoothLog f hf) A 0
  have h := hs.unique hlog
  simpa only [specialOrbit, specialFlow_zero, mul_one] using h

theorem specialFrameDeriv_smoothInv_apply {n : ℕ} (K : Skew n)
    (f : SmoothFunctions n) (hf : ∀ A, 0 < f A) (A : SpecialOrthogonal n) :
    specialFrameDeriv K (smoothInv f hf) A = -(specialFrameDeriv K f A) / (f A)^2 := by
  have ho := specialOrbit_scalar_hasDerivAt K f A 0
  have hinv := ho.inv (by
    simpa only [specialOrbit, specialFlow_zero, mul_one] using (ne_of_gt (hf A)))
  have hs := specialOrbit_scalar_hasDerivAt K (smoothInv f hf) A 0
  have h := hs.unique hinv
  simpa only [specialOrbit, specialFlow_zero, mul_one] using h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogarithm

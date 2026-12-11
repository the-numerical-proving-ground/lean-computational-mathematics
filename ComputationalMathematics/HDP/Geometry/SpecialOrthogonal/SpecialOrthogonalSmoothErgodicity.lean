import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalConnectedness
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy
import ComputationalMathematics.Geometry.Manifold.ZeroDerivativeLocalConstancy

/-!
# Actual smooth frame-operator kernel consists of constants on SO

Actual Haar energy proves that a genuine smooth scalar function annihilated
by the actual normalized frame sum of squares has zero actual differential.
The proved ordinary-chart zero-derivative theorem gives local constancy. The
actual SO preconnectedness witness, proved separately in every natural
dimension, is scoped locally to obtain f(A)=f(1). Conversely actual constant
functions have zero actual frame operator. No connectedness or kernel-profile
premise is supplied; no global instance or tangent norm is installed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothErgodicity
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalLieBracket
  OrthogonalHaarEnergy SpecialOrthogonalConnectedness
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
local instance specialOne (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) 1 (SpecialOrthogonal n) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Actual zero frame operator gives local constancy through genuine charts. -/
theorem isLocallyConstant_of_generator_eq_zero {n : ℕ} (f : Smooth n)
    (hL : specialFrameSumSquares f = 0) : IsLocallyConstant (f : SpecialOrthogonal n → ℝ) := by
  apply NumStability.ManifoldZeroDerivativeLocalConstancy.contMDiff_isLocallyConstant_of_mfderiv_eq_zero
    f.contMDiff
  intro A
  exact modelDerivative_eq_zero_of_generator_eq_zero f hL A

/-- The actual proved connectedness witness upgrades local constancy globally,
with no connectedness hypothesis on the theorem. -/
theorem value_eq_at_one_of_generator_eq_zero {n : ℕ} (f : Smooth n)
    (hL : specialFrameSumSquares f = 0) (A : SpecialOrthogonal n) : f A = f 1 := by
  let : PreconnectedSpace (SpecialOrthogonal n) := specialOrthogonal_preconnectedSpace n
  exact (isLocallyConstant_of_generator_eq_zero f hL).apply_eq_of_preconnectedSpace A 1

/-- Equality as genuine bundled smooth functions, not merely an unbound profile. -/
theorem smooth_eq_const_of_generator_eq_zero {n : ℕ} (f : Smooth n)
    (hL : specialFrameSumSquares f = 0) : f = (ContMDiffMap.const (f 1) : Smooth n) := by
  apply ContMDiffMap.ext
  intro A
  exact value_eq_at_one_of_generator_eq_zero f hL A

/-- Actual scalar manifold differentiation of an actual constant smooth map. -/
theorem specialFrameDeriv_const {n : ℕ} (K : Skew n) (c : ℝ) :
    specialFrameDeriv K (ContMDiffMap.const c : Smooth n) = 0 := by
  apply ContMDiffMap.ext
  intro A
  rw [specialFrameDeriv_apply]
  change mfderiv (𝓘(ℝ, Skew n)) 𝓘(ℝ) (fun _ : SpecialOrthogonal n => c) A
    (OrthogonalTangentFrame.specialFrame K A) = 0
  rw [mfderiv_const, zero_apply]

/-- Constants are actually annihilated by the existing normalized frame operator. -/
theorem generator_const {n : ℕ} (c : ℝ) :
    specialFrameSumSquares (ContMDiffMap.const c : Smooth n) = 0 := by
  have hz (K : Skew n) : specialFrameDeriv K (0 : Smooth n) = 0 :=
    (specialFrameDerivation n K).map_zero
  simp only [specialFrameSumSquares, specialFrameDeriv_const, hz, Finset.sum_const_zero]

theorem generator_eq_zero_of_value_const {n : ℕ} (f : Smooth n) (c : ℝ)
    (hf : ∀ A, f A = c) : specialFrameSumSquares f = 0 := by
  have heq : f = (ContMDiffMap.const c : Smooth n) := by
    apply ContMDiffMap.ext
    exact hf
  rw [heq]
  exact generator_const c

/-- The genuine all-smooth kernel-to-constants characterization, including
n=0 and n=1, for the actual operator and chosen SO atlas. -/
theorem generator_eq_zero_iff_value_at_one {n : ℕ} (f : Smooth n) :
    specialFrameSumSquares f = 0 ↔ ∀ A : SpecialOrthogonal n, f A = f 1 := by
  constructor
  · exact fun hL A => value_eq_at_one_of_generator_eq_zero f hL A
  · exact generator_eq_zero_of_value_const f (f 1)

end NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothErgodicity

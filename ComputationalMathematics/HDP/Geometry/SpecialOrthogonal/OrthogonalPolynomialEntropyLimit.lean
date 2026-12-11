import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatConvergence
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatLaws
import ComputationalMathematics.Analysis.Probability.Herbst
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Actual polynomial heat entropy tends to zero

The existing literal Herbst.entropy is continuous on actual continuous functions
under the original sup norm: x log x is continuous on all real numbers, actual
continuous postcomposition preserves continuity, and the actual Haar integral
is an already proved CLM. The proved original-norm convergence of the actual
polynomial flow therefore gives convergence of its actual entropy to that of
its literal Haar constant, which is zero. No entropy limit or convergence
profile is assumed. The result also covers positive initial functions without
requiring a separate range-bound premise for this continuity argument.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyLimit
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFiniteHeatProperties OrthogonalPolynomialFunctions
  OrthogonalPolynomialHeatCompatibility OrthogonalPolynomialCoercivity
  OrthogonalPolynomialHeatConvergence OrthogonalContinuousHeatLaws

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
-- Exactly the original four finite-flow norm witnesses.
/-- The supremum norm on a subspace `E` of smooth functions on the special orthogonal group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed-space structure on `E` induced by its inclusion into continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- Continuous linear endomorphisms of `E` as a normed algebra over `ℚ`, by restriction of
scalars. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- The existing actual integral entropy is continuous for the original
continuous-function sup norm. No positivity or entropy profile is assumed. -/
theorem continuous_haarEntropy (n : ℕ) :
    Continuous (fun f : C(SpecialOrthogonal n, ℝ) =>
      NumStability.Probability.Herbst.entropy (probabilityHaar n) f) := by
  let phi : C(ℝ, ℝ) := ⟨fun x => x * Real.log x, Real.continuous_mul_log⟩
  have hraw : Continuous (fun f : C(SpecialOrthogonal n, ℝ) =>
      continuousHaarMean n (phi.comp f)) :=
    (continuousHaarMean n).continuous.comp phi.continuous_postcomp
  have hnorm : Continuous (fun f : C(SpecialOrthogonal n, ℝ) =>
      continuousHaarMean n f * Real.log (continuousHaarMean n f)) :=
    Real.continuous_mul_log.comp (continuousHaarMean n).continuous
  exact hraw.sub hnorm

/-- Actual probability entropy of every actual constant is zero. -/
theorem haarEntropy_const (n : ℕ) (c : ℝ) :
    NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (ContinuousMap.const (SpecialOrthogonal n) c) = 0 := by
  simp only [NumStability.Probability.Herbst.entropy, ContinuousMap.coe_const, Function.const_apply,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- The actual original-supnorm finite flow has the same literal Haar
constant limit in the actual continuous-function space. -/
theorem polynomialFlow_continuousInclusion_tendsto_haarConstant {n d : ℕ}
    (f : polynomialSpace n d) :
    Tendsto (fun t : ℝ => continuousInclusion (polynomialSpace n d) (polynomialFlow n d t f))
      atTop (𝓝 (ContinuousMap.const (SpecialOrthogonal n)
        (∫ A, f.val A ∂probabilityHaar n))) := by
  let J : polynomialSpace n d →L[ℝ] C(SpecialOrthogonal n, ℝ) :=
    LinearMap.toContinuousLinearMap (continuousInclusion (polynomialSpace n d))
  have h := J.continuous.continuousAt.tendsto.comp (polynomialFlow_tendsto_haarConstant f)
  have hc : J (polynomialHaarConstant f) = ContinuousMap.const (SpecialOrthogonal n)
      (∫ A, f.val A ∂probabilityHaar n) := by
    apply ContinuousMap.ext
    intro A
    exact polynomialHaarConstant_apply f A
  rw [hc] at h
  exact h

/-- Actual finite-polynomial heat entropy converges to zero, by the proved
flow convergence and continuity of the existing literal entropy. -/
theorem polynomialFlow_entropy_tendsto_zero {n d : ℕ} (f : polynomialSpace n d) :
    Tendsto (fun t : ℝ => NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (polynomialFlow n d t f).val) atTop (𝓝 0) := by
  have h := (continuous_haarEntropy n).continuousAt.tendsto.comp
    (polynomialFlow_continuousInclusion_tendsto_haarConstant f)
  rw [haarEntropy_const] at h
  exact h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyLimit

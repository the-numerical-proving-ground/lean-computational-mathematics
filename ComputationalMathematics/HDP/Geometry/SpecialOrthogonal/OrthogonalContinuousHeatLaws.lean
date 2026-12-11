import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatExtension
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Genuine laws of the actual continuous polynomial-flow extension

Finite exponential laws give identity, one preservation, Haar preservation
and composition on the polynomial core. Density and uniqueness transfer these
equality laws to the constructed continuous operators. Positivity follows from
unitality and contraction by a real continuous-function norm argument.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatLaws
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFrameScalarCalculus
  OrthogonalPolynomialFunctions OrthogonalPolynomialDensity OrthogonalPolynomialHeatCompatibility
  OrthogonalFiniteSmoothHeat OrthogonalFiniteHeatProperties OrthogonalFiniteHeatSemigroup
  OrthogonalPolynomialCoreHeat OrthogonalContinuousHeatExtension
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- The actual constant one belongs to the literal polynomial core. -/
def coreOne (n : ℕ) : Core n := ⟨1, (polynomialAlgebra n).one_mem⟩

theorem rawFlow_zero {n : ℕ} (f : Core n) : rawFlow 0 f = f.val := by
  change continuousInclusion (polynomialSpace n (representative f).1)
    (polynomialFlow n (representative f).1 0 (representative f).2) = f.val
  rw [polynomialFlow, exponentialFlow_zero]
  exact representative_spec f

theorem rawFlow_one (n : ℕ) (t : ℝ≥0) : rawFlow t (coreOne n) = 1 := by
  let e1 : polynomialSpace n 0 := ⟨1, polynomialSpace_contains_one n 0⟩
  have he : continuousInclusion (polynomialSpace n 0) e1 = (coreOne n).val := rfl
  rw [rawFlow_eq_of_representative t (coreOne n) 0 e1 he]
  exact congrArg (continuousInclusion (polynomialSpace n 0))
    (exponentialFlow_one (polynomialSpace n 0) (polynomialStable n 0)
      (polynomialSpace_contains_one n 0) (t : ℝ) t.property)

/-- The actual polynomial exponential inherits genuine finite time addition. -/
theorem polynomialFlow_time_add (n d : ℕ) (s t : ℝ) (f : polynomialSpace n d) :
    polynomialFlow n d (s + t) f = polynomialFlow n d s (polynomialFlow n d t f) :=
  exponentialFlow_add (polynomialSpace n d) (polynomialStable n d) s t f

/-- Representative independence transfers actual time addition to the actual core. -/
theorem rawFlow_time_add {n : ℕ} (s t : ℝ≥0) (f : Core n) :
    rawFlow (s + t) f = rawFlow s (coreFlow t f) := by
  let r := representative f
  have htRep : continuousInclusion (polynomialSpace n r.1)
      (polynomialFlow n r.1 (t : ℝ) r.2) = (coreFlow t f).val := rfl
  rw [rawFlow_eq_of_representative s (coreFlow t f) r.1
    (polynomialFlow n r.1 (t : ℝ) r.2) htRep]
  change continuousInclusion (polynomialSpace n r.1)
      (polynomialFlow n r.1 ((s + t : ℝ≥0) : ℝ) r.2) =
    continuousInclusion (polynomialSpace n r.1)
      (polynomialFlow n r.1 (s : ℝ) (polynomialFlow n r.1 (t : ℝ) r.2))
  rw [NNReal.coe_add, polynomialFlow_time_add]

/-- Actual finite Haar mean preservation transfers to the literal core values. -/
theorem integral_rawFlow_eq {n : ℕ} (t : ℝ≥0) (f : Core n) :
    (∫ A, rawFlow t f A ∂probabilityHaar n) = ∫ A, f.val A ∂probabilityHaar n := by
  let r := representative f
  change (∫ A, (exponentialFlow (polynomialSpace n r.1) (polynomialStable n r.1)
    (t : ℝ) r.2).val A ∂probabilityHaar n) = _
  calc
    _ = ∫ A, r.2.val A ∂probabilityHaar n :=
      exponentialFlow_haarMean_eq (polynomialSpace n r.1) (polynomialStable n r.1) r.2 (t : ℝ)
    _ = ∫ A, f.val A ∂probabilityHaar n := by
      apply integral_congr_ae
      exact Eventually.of_forall fun A =>
        congrArg (fun q : C(SpecialOrthogonal n, ℝ) => q A) (representative_spec f)

/-- Dense uniqueness proves the actual identity operator at time zero. -/
theorem continuousAction_zero (n : ℕ) :
    continuousAction n 0 = ContinuousLinearMap.id ℝ C(SpecialOrthogonal n, ℝ) := by
  apply continuousAction_unique n 0
  intro f
  exact (rawFlow_zero f).symm

/-- The actual constant one is preserved, inherited from the actual finite flow. -/
theorem continuousAction_one (n : ℕ) (t : ℝ≥0) : continuousAction n t (1 : C(SpecialOrthogonal n, ℝ)) = 1 :=
  (continuousAction_apply_core n t (coreOne n)).trans (rawFlow_one n t)

/-- Dense uniqueness transfers the actual core composition law to all continuous functions. -/
theorem continuousAction_time_add (n : ℕ) (s t : ℝ≥0) :
    continuousAction n (s + t) = (continuousAction n s).comp (continuousAction n t) := by
  apply continuousAction_unique n (s + t)
  intro f
  change continuousAction n s (continuousAction n t f.val) = rawFlow (s + t) f
  rw [continuousAction_apply_core n t f]
  change continuousAction n s (coreFlow t f).val = rawFlow (s + t) f
  rw [continuousAction_apply_core n s (coreFlow t f)]
  exact (rawFlow_time_add s t f).symm

/-- A real unital contraction on continuous functions is positive; all its
needed properties here have been proved for the actual constructed operator. -/
theorem continuousAction_nonneg (n : ℕ) (t : ℝ≥0) (f : C(SpecialOrthogonal n, ℝ))
    (hf : ∀ A, 0 ≤ f A) (A : SpecialOrthogonal n) : 0 ≤ continuousAction n t f A := by
  have hb : ‖‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro B
    change ‖‖f‖ * (1 : ℝ) - f B‖ ≤ ‖f‖
    rw [mul_one, Real.norm_eq_abs]
    apply abs_le.mpr
    have hu := f.apply_le_norm B
    have hM := norm_nonneg f
    constructor <;> linarith [hf B]
  have hT : ‖continuousAction n t (‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f)‖ ≤ ‖f‖ :=
    (norm_continuousAction_apply_le n t _).trans hb
  have hmap : continuousAction n t (‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f) =
      ‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - continuousAction n t f := by
    rw [map_sub, map_smul, continuousAction_one]
  have hpoint : ‖f‖ - continuousAction n t f A ≤ ‖f‖ := by
    calc
      _ = continuousAction n t (‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f) A := by
        have hpointMap := congrArg (fun q : C(SpecialOrthogonal n, ℝ) => q A) hmap
        change continuousAction n t (‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f) A =
          ‖f‖ * (1 : ℝ) - continuousAction n t f A at hpointMap
        simpa only [mul_one] using hpointMap.symm
      _ ≤ ‖continuousAction n t (‖f‖ • (1 : C(SpecialOrthogonal n, ℝ)) - f)‖ :=
        (continuousAction n t _).apply_le_norm A
      _ ≤ ‖f‖ := hT
  linarith

/-- Every actual continuous function is integrable for actual compact Haar probability. -/
theorem continuous_integrable (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    Integrable f (probabilityHaar n) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The actual Haar integral as a genuine real linear functional. -/
def continuousHaarMeanLinear (n : ℕ) : C(SpecialOrthogonal n, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ A, f A ∂probabilityHaar n
  map_add' f g := by
    change (∫ A, f A + g A ∂probabilityHaar n) = _
    exact integral_add (continuous_integrable n f) (continuous_integrable n g)
  map_smul' c f := by
    change (∫ A, c • f A ∂probabilityHaar n) = c • _
    exact integral_smul c f

theorem norm_continuousHaarMean_le (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    ‖continuousHaarMeanLinear n f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := probabilityHaar n)
    (C := ‖f‖) (Eventually.of_forall fun A => f.norm_coe_le_norm A)
  change ‖∫ A, f A ∂probabilityHaar n‖ ≤ ‖f‖
  simpa only [probReal_univ, mul_one] using h

/-- This CLM is constructed from the actual integral and proved probability norm bound. -/
def continuousHaarMean (n : ℕ) : C(SpecialOrthogonal n, ℝ) →L[ℝ] ℝ :=
  (continuousHaarMeanLinear n).mkContinuous 1
    (by intro f; simpa only [one_mul] using norm_continuousHaarMean_le n f)

theorem continuousHaarMean_apply (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    continuousHaarMean n f = ∫ A, f A ∂probabilityHaar n := rfl

/-- Genuine Haar preservation of the actual extended operator follows by dense equality. -/
theorem continuousAction_haarMean_eq (n : ℕ) (t : ℝ≥0) (f : C(SpecialOrthogonal n, ℝ)) :
    (∫ A, continuousAction n t f A ∂probabilityHaar n) = ∫ A, f A ∂probabilityHaar n := by
  have hfun : (fun g : C(SpecialOrthogonal n, ℝ) => continuousHaarMean n (continuousAction n t g)) =
      fun g => continuousHaarMean n g :=
    (coreInclusion_denseRange n).equalizer
      ((continuousHaarMean n).continuous.comp (continuousAction n t).continuous)
      (continuousHaarMean n).continuous (by
        funext g
        change (∫ A, continuousAction n t g.val A ∂probabilityHaar n) =
          ∫ A, g.val A ∂probabilityHaar n
        rw [continuousAction_apply_core n t g]
        exact integral_rawFlow_eq t g)
  exact congrFun hfun f

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatLaws

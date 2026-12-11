import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTranslatedKernel
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialDensity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarTranslations
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Polynomial range of the actual Haar convolution

The degree-bounded smooth polynomial image in canonical C(SO) is finite
dimensional and closed. Actual translated kernels lie in that image, and their
continuous-function-valued Haar integral stays there by closed convexity.
Actual right-Haar invariance identifies this integral with the literal left
convolution. Every continuous input therefore has a genuine smooth polynomial
convolution of degree at most m, in every finite dimension. All integration uses
the original continuous sup norm; no polynomial norm is replaced. Uniform
approximation and Lipschitz preservation are separate results.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelRange
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialTranslatedKernel OrthogonalPolynomialKernelProbability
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

/-- The image of `polynomialSpace n m` among continuous functions. -/
def continuousPolynomialSpace (n m : ℕ) : Submodule ℝ C(SpecialOrthogonal n, ℝ) :=
  (polynomialSpace n m).map (smoothToContinuous n).toLinearMap

theorem continuousPolynomialSpace_finiteDimensional (n m : ℕ) :
    FiniteDimensional ℝ (continuousPolynomialSpace n m) := by
  let : FiniteDimensional ℝ (polynomialSpace n m) := polynomialSpace_finiteDimensional n m
  unfold continuousPolynomialSpace
  infer_instance

theorem continuousPolynomialSpace_isClosed (n m : ℕ) :
    IsClosed (continuousPolynomialSpace n m : Set C(SpecialOrthogonal n, ℝ)) := by
  let := continuousPolynomialSpace_finiteDimensional n m
  exact Submodule.isClosed_of_finiteDimensional _

/-- The normalized kernel translated by `C`, as a continuous function. -/
def shiftedKernel (n m : ℕ) (C : SpecialOrthogonal n) : C(SpecialOrthogonal n, ℝ) :=
  smoothToContinuous n (translatedNormalizedKernel n m C)

theorem shiftedKernel_apply (n m : ℕ) (C A : SpecialOrthogonal n) :
    shiftedKernel n m C A = normalizedSeed n m (C * A⁻¹) :=
  translatedNormalizedKernel_apply m C A

theorem shiftedKernel_mem (n m : ℕ) (C : SpecialOrthogonal n) :
    shiftedKernel n m C ∈ continuousPolynomialSpace n m :=
  Submodule.mem_map.mpr ⟨translatedNormalizedKernel n m C,
    translatedNormalizedKernel_mem_polynomialSpace n m C, rfl⟩

theorem shiftedKernel_continuous (n m : ℕ) :
    Continuous (shiftedKernel n m) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (normalizedSeed n m : SpecialOrthogonal n → ℝ) :=
    (normalizedSeed n m).contMDiff.continuous
  exact (hc.comp (continuous_fst.mul continuous_snd.inv)).congr
    (fun p => (shiftedKernel_apply n m p.1 p.2).symm)

theorem weightedKernel_integrable (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    Integrable (fun C => f C • shiftedKernel n m C) (probabilityHaar n) :=
  (f.continuous.smul (shiftedKernel_continuous n m)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The Haar integral of `f C • shiftedKernel n m C` over `C`, a convolution of `f`. -/
def polynomialConvolution (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) : C(SpecialOrthogonal n, ℝ) :=
  ∫ C, f C • shiftedKernel n m C ∂probabilityHaar n

theorem polynomialConvolution_mem (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    polynomialConvolution n m f ∈ continuousPolynomialSpace n m := by
  apply (continuousPolynomialSpace n m).convex.integral_mem
    (continuousPolynomialSpace_isClosed n m)
  · exact Filter.Eventually.of_forall (fun C =>
      (continuousPolynomialSpace n m).smul_mem (f C) (shiftedKernel_mem n m C))
  · exact weightedKernel_integrable n m f

theorem polynomialConvolution_apply (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ))
    (A : SpecialOrthogonal n) :
    polynomialConvolution n m f A =
      ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n := by
  unfold polynomialConvolution
  rw [ContinuousMap.integral_apply (weightedKernel_integrable n m f)]
  change (∫ C, f C * shiftedKernel n m C A ∂probabilityHaar n) = _
  simp_rw [shiftedKernel_apply]
  have h := HaarTranslations.integral_right_translate n A
    (fun C => f C * normalizedSeed n m (C * A⁻¹))
  calc
    _ = ∫ B, f (B * A) * normalizedSeed n m ((B * A) * A⁻¹) ∂probabilityHaar n := h.symm
    _ = ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun B => by
        change f (B * A) * normalizedSeed n m ((B * A) * A⁻¹) =
          normalizedSeed n m B * f (B * A)
        rw [mul_inv_cancel_right, mul_comm])

theorem exists_smooth_polynomial_convolution (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    ∃ g : SmoothFunctions n, g ∈ polynomialSpace n m ∧
      ∀ A, g A = ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n := by
  obtain ⟨g, hg, hgeq⟩ := Submodule.mem_map.mp (polynomialConvolution_mem n m f)
  refine ⟨g, hg, fun A => ?_⟩
  exact (congrArg (fun q : C(SpecialOrthogonal n, ℝ) => q A) hgeq).trans
    (polynomialConvolution_apply n m f A)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelRange

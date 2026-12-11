import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gradient decay for actual finite polynomial heat evolution

This leaf uses the actual interpolation derivative. Positivity of the actual finite flow transports the actual
Gamma2 lower bound. A scalar integrating-factor argument gives actual
Gamma(P_t f) <= exp(-2 kappa t) P_t Gamma(f), kappa = ((n : R)-2)/4.
The real coefficient is never assumed nonnegative; all natural dimensions
and empty frame bases remain included. No global heat/entropy/concentration
claim follows from this finite-polynomial result alone.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGradientDecay

/-- A genuine scalar derivative inequality implies the endpoint bound by
monotonicity of the explicitly differentiated integrating factor. -/
theorem integrating_factor_endpoint_bound (F F' : ℝ → ℝ) (c t : ℝ) (ht : 0 ≤ t)
    (hF : ∀ s, HasDerivAt F (F' s) s)
    (hle : ∀ s ∈ Icc 0 t, c * F s ≤ F' s) :
    F 0 ≤ Real.exp (-c * t) * F t := by
  let G : ℝ → ℝ := fun s => Real.exp (-c * s) * F s
  have hG (s : ℝ) : HasDerivAt G
      (Real.exp (-c * s) * (F' s - c * F s)) s := by
    have he := (Real.hasDerivAt_exp (-c*s)).comp s
      ((hasDerivAt_id s).const_mul (-c))
    have h := he.mul (hF s)
    convert! h using 1
    dsimp only [G, Function.comp_def, Pi.mul_apply]
    ring
  have hm : MonotoneOn G (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) t)
      (continuous_iff_continuousAt.mpr (fun s => (hG s).continuousAt)).continuousOn
      (fun s _ => (hG s).hasDerivWithinAt)
      (fun s hs => mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hle s (interior_subset hs))))
  have h := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simpa only [G, mul_zero, Real.exp_zero, one_mul] using h

open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalFrameGammaTwo
  OrthogonalPolynomialFunctions OrthogonalPolynomialFrameInvariance
  OrthogonalFiniteSmoothHeat OrthogonalFiniteHeatProperties
  OrthogonalPolynomialHeatInterpolation
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The supremum norm on a subspace `E` of smooth real functions on the special orthogonal group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed space structure on `E` induced by its inclusion into continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- The rational normed algebra structure on continuous linear endomorphisms of `E`, by
restriction of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Positivity transports the actual pointwise Gamma2 bound through the
actual doubled-degree finite heat flow. -/
theorem exponentialFlow_polynomialGamma2_ge {n d : ℕ}
    (f : polynomialSpace n d) (s : ℝ) (hs : 0 ≤ s) (P : SpecialOrthogonal n) :
    (((n : ℝ)-2)/4) *
      (exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace
        s (polynomialGamma f)).val P ≤
      (exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace
        s (polynomialGamma2 f)).val P := by
  let k : ℝ := ((n : ℝ)-2)/4
  let r : polynomialSpace n (d+d) := polynomialGamma2 f - k • polynomialGamma f
  have hr : ∀ Q, 0 ≤ r.val Q := by
    intro Q
    change 0 ≤ specialFrameGamma2 f.val Q - k * specialFrameGamma f.val Q
    exact sub_nonneg.mpr (specialFrameGamma2_ge f.val Q)
  have h := exponentialFlow_nonneg (polynomialSpace n (d+d))
    specialFrameSumSquares_mem_polynomialSpace r hr s hs P
  have heq : exponentialFlow (polynomialSpace n (d+d))
      specialFrameSumSquares_mem_polynomialSpace s r =
      exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace
        s (polynomialGamma2 f) - k •
      exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace
        s (polynomialGamma f) := by
    calc
      exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s r =
        exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
          (polynomialGamma2 f) +
        exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
          (-(k • polynomialGamma f)) :=
        OrthogonalFiniteHeatSemigroup.exponentialFlow_map_add
          (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
          (polynomialGamma2 f) (-(k • polynomialGamma f))
      _ = _ := by
        rw [exponentialFlow_neg,
          OrthogonalFiniteHeatSemigroup.exponentialFlow_map_smul]
        rfl
  rw [heq] at h
  change 0 ≤ (exponentialFlow (polynomialSpace n (d+d))
    specialFrameSumSquares_mem_polynomialSpace s (polynomialGamma2 f)).val P -
      k * (exponentialFlow (polynomialSpace n (d+d))
        specialFrameSumSquares_mem_polynomialSpace s (polynomialGamma f)).val P at h
  exact sub_nonneg.mp h

/-- The actual interpolation derivative satisfies the proved curvature
inequality; coefficient positivity is not required. -/
theorem polynomialInterpolation_derivative_ge {n d : ℕ}
    (f : polynomialSpace n d) (t s : ℝ) (hs : 0 ≤ s) (P : SpecialOrthogonal n) :
    (2 * (((n : ℝ)-2)/4)) * (polynomialInterpolation f t s).val P ≤
      2 * (exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
        (polynomialGamma2 (exponentialFlow (polynomialSpace n d)
          specialFrameSumSquares_mem_polynomialSpace (t-s) f))).val P := by
  have h := exponentialFlow_polynomialGamma2_ge
    (exponentialFlow (polynomialSpace n d) specialFrameSumSquares_mem_polynomialSpace (t-s) f) s hs P
  change (2 * (((n : ℝ)-2)/4)) *
    (exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
      (polynomialGamma (exponentialFlow (polynomialSpace n d)
        specialFrameSumSquares_mem_polynomialSpace (t-s) f))).val P ≤ _
  nlinarith

/-- Genuine finite polynomial heat gradient decay, deduced from actual
interpolation, actual Gamma2 and actual flow positivity. -/
theorem polynomialHeat_gradient_decay {n d : ℕ}
    (f : polynomialSpace n d) (t : ℝ) (ht : 0 ≤ t) (P : SpecialOrthogonal n) :
    specialFrameGamma (exponentialFlow (polynomialSpace n d)
      specialFrameSumSquares_mem_polynomialSpace t f).val P ≤
      Real.exp (-(2 * (((n : ℝ)-2)/4)) * t) *
        (exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace t
          (polynomialGamma f)).val P := by
  have h := integrating_factor_endpoint_bound
    (fun s => (polynomialInterpolation f t s).val P)
    (fun s => 2 * (exponentialFlow (polynomialSpace n (d+d))
      specialFrameSumSquares_mem_polynomialSpace s
      (polynomialGamma2 (exponentialFlow (polynomialSpace n d)
        specialFrameSumSquares_mem_polynomialSpace (t-s) f))).val P)
    (2 * (((n : ℝ)-2)/4)) t ht
    (fun s => polynomialInterpolation_scalar_hasDerivAt f t s P)
    (fun s hs => polynomialInterpolation_derivative_ge f t s hs.1 P)
  rw [polynomialInterpolation_zero, polynomialInterpolation_self] at h
  exact h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGradientDecay

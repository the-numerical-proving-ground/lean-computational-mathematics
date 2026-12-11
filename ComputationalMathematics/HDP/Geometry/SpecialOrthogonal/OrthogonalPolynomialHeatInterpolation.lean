import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGamma
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual Gamma interpolation derivative for finite polynomial heat evolution

The actual cross-Gamma is a bilinear map on smooth functions. Actual polynomial
product and frame-invariance theorems restrict its values from E_d x E_d to
E_(d+d). Finite dimensionality makes this actual map continuously bilinear
under the identical finite-function sup norms used by the actual flow.

A product rule for actual exponential endomorphisms and this actual bilinear
map computes the interpolation derivative. The resulting algebraic expression
is twice the existing actual Gamma2 definition. This is a derivative identity;
no gradient-decay, global heat, entropy or concentration conclusion is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation

section ExponentialProductRule
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
/-- The rational normed algebra structure on continuous linear endomorphisms of `E`, by restriction
of scalars from `ℝ`. -/
local instance endRatE : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
/-- The rational normed algebra structure on continuous linear endomorphisms of `H`, by restriction
of scalars from `ℝ`. -/
local instance endRatH : NormedAlgebra ℚ (H →L[ℝ] H) :=
  NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)

/-- Genuine product and bilinear chain rules for the actual exponential
interpolation. No supplied evolution or interpolation derivative is assumed. -/
theorem bilinear_exponential_interpolation_hasDerivAt
    (A : E →L[ℝ] E) (B : H →L[ℝ] H) (Q : E →L[ℝ] E →L[ℝ] H)
    (f : E) (t s : ℝ) :
    let u := NormedSpace.exp ((t - s) • A) f
    HasDerivAt (fun r => NormedSpace.exp (r • B)
      (Q (NormedSpace.exp ((t - r) • A) f) (NormedSpace.exp ((t - r) • A) f)))
      (NormedSpace.exp (s • B) (B (Q u u) + Q u (-(A u)) + Q (-(A u)) u)) s := by
  dsimp only
  let u := NormedSpace.exp ((t - s) • A) f
  have he : HasDerivAt (fun r => NormedSpace.exp (r • A) f) (A u) (t - s) := by
    simpa only [mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' A (t-s)).clm_apply (hasDerivAt_const (t-s) f)
  have hu : HasDerivAt (fun r => NormedSpace.exp ((t-r) • A) f) (-(A u)) s := by
    simpa only [Function.comp_def, zero_sub, neg_one_smul] using
      he.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hq := ContinuousLinearMap.hasDerivAt_of_bilinear (B := Q)
    (fun _ => hu) (fun _ => hu)
  have h := (hasDerivAt_exp_smul_const B s).clm_apply hq
  simpa only [mul_apply_eq_comp, map_add, add_assoc] using h

end ExponentialProductRule

open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalFrameGammaTwo
  OrthogonalPolynomialFunctions OrthogonalPolynomialFrameInvariance
  OrthogonalPolynomialGamma OrthogonalFiniteSmoothHeat

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The actual polarized frame Gamma, bilinear on genuine smooth functions. -/
def crossGamma (n : ℕ) : Smooth n →ₗ[ℝ] Smooth n →ₗ[ℝ] Smooth n :=
  ∑ i : SkewOrthonormalBasis.UpperPair n,
    (LinearMap.mul ℝ (Smooth n)).compl₁₂
      (specialFrameDerivation n (SkewOrthonormalBasis.basis n i))
      (specialFrameDerivation n (SkewOrthonormalBasis.basis n i))

theorem crossGamma_apply {n : ℕ} (f g : Smooth n) :
    crossGamma n f g = ∑ i : SkewOrthonormalBasis.UpperPair n,
      specialFrameDeriv (SkewOrthonormalBasis.basis n i) f *
        specialFrameDeriv (SkewOrthonormalBasis.basis n i) g := by
  simp only [crossGamma, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    specialFrameDerivation_apply]
  rfl

theorem crossGamma_symm {n : ℕ} (f g : Smooth n) :
    crossGamma n f g = crossGamma n g f := by
  rw [crossGamma_apply, crossGamma_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

theorem crossGamma_self {n : ℕ} (f : Smooth n) :
    crossGamma n f f = specialFrameGamma f := by
  rw [crossGamma_apply]
  rfl

/-- Genuine product closure and frame degree invariance give the actual
cross-Gamma degree bound; no closure assumption is supplied. -/
theorem crossGamma_mem_polynomialSpace {n d : ℕ}
    (f g : Smooth n) (hf : f ∈ polynomialSpace n d) (hg : g ∈ polynomialSpace n d) :
    crossGamma n f g ∈ polynomialSpace n (d+d) := by
  rw [crossGamma_apply]
  apply (polynomialSpace n (d+d)).sum_mem
  intro i hi
  exact polynomialSpace_mul_mem _ _
    (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) f hf)
    (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n i) g hg)

/-- Literal Gamma2 algebra after polarizing the two gradient-generator terms. -/
theorem crossGamma_generator_identity {n : ℕ} (f : Smooth n) :
    specialFrameSumSquares (specialFrameGamma f) -
      crossGamma n f (specialFrameSumSquares f) -
      crossGamma n (specialFrameSumSquares f) f = (2 : ℝ) • specialFrameGamma2 f := by
  rw [crossGamma_symm (specialFrameSumSquares f) f]
  unfold specialFrameGamma2
  rw [← crossGamma_apply]
  simp only [smul_sub, smul_smul]
  norm_num
  simp only [two_smul]
  abel

/-- The actual bilinear polynomial Gamma, with all polynomial relations
retained in the existing image subspaces. -/
def polynomialGammaBilinear (n d : ℕ) :
    polynomialSpace n d →ₗ[ℝ] polynomialSpace n d →ₗ[ℝ] polynomialSpace n (d+d) :=
  LinearMap.mk₂ ℝ
    (fun f g => ⟨crossGamma n f.val g.val,
      crossGamma_mem_polynomialSpace f.val g.val f.property g.property⟩)
    (by
      intro f g h
      apply Subtype.ext
      exact LinearMap.congr_fun ((crossGamma n).map_add f.val g.val) h.val)
    (by
      intro c f g
      apply Subtype.ext
      exact LinearMap.congr_fun ((crossGamma n).map_smul c f.val) g.val)
    (by
      intro f g h
      apply Subtype.ext
      exact (crossGamma n f.val).map_add g.val h.val)
    (by
      intro c f g
      apply Subtype.ext
      exact (crossGamma n f.val).map_smul c g.val)

/-- The norm on a subspace `E` of smooth functions induced by the sup norm of the underlying
continuous functions. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed space structure on a subspace `E` of smooth functions induced by the sup norm of
the underlying continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- The rational normed algebra structure on continuous linear endomorphisms of `E`, by restriction
of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
-- Freeze the actual flow/norm conversion with arbitrary finite subspaces,
-- before specializing to the concrete polynomial image carriers.
private theorem finite_bilinear_interpolation_hasDerivAt {n : ℕ}
    (E H : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hE : ∀ f ∈ E, specialFrameSumSquares f ∈ E)
    (hH : ∀ f ∈ H, specialFrameSumSquares f ∈ H)
    (Q : E →L[ℝ] E →L[ℝ] H) (f : E) (t s : ℝ) :
    let u := exponentialFlow E hE (t-s) f
    HasDerivAt (fun r => exponentialFlow H hH r
      (Q (exponentialFlow E hE (t-r) f) (exponentialFlow E hE (t-r) f)))
      (exponentialFlow H hH s
        (restrictedGenerator H hH (Q u u) + Q u (-(restrictedGenerator E hE u)) +
          Q (-(restrictedGenerator E hE u)) u)) s := by
  exact bilinear_exponential_interpolation_hasDerivAt
    (LinearMap.toContinuousLinearMap (restrictedGenerator E hE))
    (LinearMap.toContinuousLinearMap (restrictedGenerator H hH)) Q f t s

local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Finite-dimensional conversion of both slots of the actual bilinear map,
under the identical actual finite-function norm witnesses. -/
def polynomialGammaCLM (n d : ℕ) :
    polynomialSpace n d →L[ℝ] polynomialSpace n d →L[ℝ] polynomialSpace n (d+d) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (polynomialSpace n d →ₗ[ℝ] polynomialSpace n (d+d)) ≃ₗ[ℝ]
        (polynomialSpace n d →L[ℝ] polynomialSpace n (d+d))).toLinearMap.comp
          (polynomialGammaBilinear n d))

/-- The actual diagonal Gamma and Gamma2 in the actual doubled-degree space. -/
def polynomialGamma {n d : ℕ} (f : polynomialSpace n d) : polynomialSpace n (d+d) :=
  ⟨specialFrameGamma f.val, specialFrameGamma_mem_polynomialSpace f.val f.property⟩
/-- The iterated carré du champ `specialFrameGamma2` of a polynomial function of degree at most `d`,
as an element of the degree-`d + d` polynomial space. -/
def polynomialGamma2 {n d : ℕ} (f : polynomialSpace n d) : polynomialSpace n (d+d) :=
  ⟨specialFrameGamma2 f.val, specialFrameGamma2_mem_polynomialSpace f.val f.property⟩

theorem polynomialGammaCLM_self {n d : ℕ} (f : polynomialSpace n d) :
    polynomialGammaCLM n d f f = polynomialGamma f := by
  apply Subtype.ext
  exact crossGamma_self f.val

/-- The restricted generator expression in the actual finite spaces equals
twice the actual Gamma2, as a subtype equality rather than a pointwise premise. -/
theorem polynomialGamma_generator_identity {n d : ℕ} (f : polynomialSpace n d) :
    let A : polynomialSpace n d →L[ℝ] polynomialSpace n d := LinearMap.toContinuousLinearMap
      (restrictedGenerator (polynomialSpace n d) specialFrameSumSquares_mem_polynomialSpace)
    let B : polynomialSpace n (d+d) →L[ℝ] polynomialSpace n (d+d) := LinearMap.toContinuousLinearMap
      (restrictedGenerator (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace)
    B (polynomialGamma f) + polynomialGammaCLM n d f (-(A f)) +
      polynomialGammaCLM n d (-(A f)) f = (2 : ℝ) • polynomialGamma2 f := by
  dsimp only
  apply Subtype.ext
  change specialFrameSumSquares (specialFrameGamma f.val) +
      crossGamma n f.val (-(specialFrameSumSquares f.val)) +
      crossGamma n (-(specialFrameSumSquares f.val)) f.val =
        (2 : ℝ) • specialFrameGamma2 f.val
  have hnR : crossGamma n f.val (-(specialFrameSumSquares f.val)) =
      -(crossGamma n f.val (specialFrameSumSquares f.val)) :=
    (crossGamma n f.val).map_neg _
  have hnL : crossGamma n (-(specialFrameSumSquares f.val)) f.val =
      -(crossGamma n (specialFrameSumSquares f.val) f.val) :=
    congrArg (fun D : Smooth n →ₗ[ℝ] Smooth n => D f.val)
      ((crossGamma n).map_neg (specialFrameSumSquares f.val))
  rw [hnR, hnL]
  simpa only [sub_eq_add_neg] using crossGamma_generator_identity f.val

/-- The actual finite polynomial interpolation curve in the doubled-degree
space. Its outer and inner evolutions are the existing actual exponentialFlow. -/
def polynomialInterpolation {n d : ℕ} (f : polynomialSpace n d) (t s : ℝ) :
    polynomialSpace n (d+d) :=
  exponentialFlow (polynomialSpace n (d+d)) specialFrameSumSquares_mem_polynomialSpace s
    (polynomialGamma
      (exponentialFlow (polynomialSpace n d) specialFrameSumSquares_mem_polynomialSpace (t-s) f))

/-- Genuine finite-vector interpolation derivative, obtained by actual
bilinear product rules and the literal Gamma2 identity. -/
theorem polynomialInterpolation_hasDerivAt {n d : ℕ}
    (f : polynomialSpace n d) (t s : ℝ) :
    HasDerivAt (fun r => polynomialInterpolation f t r)
      ((2 : ℝ) • exponentialFlow (polynomialSpace n (d+d))
        specialFrameSumSquares_mem_polynomialSpace s
        (polynomialGamma2 (exponentialFlow (polynomialSpace n d)
          specialFrameSumSquares_mem_polynomialSpace (t-s) f))) s := by
  let E := polynomialSpace n d
  let H := polynomialSpace n (d+d)
  let hE : ∀ g ∈ E, specialFrameSumSquares g ∈ E := specialFrameSumSquares_mem_polynomialSpace
  let hH : ∀ g ∈ H, specialFrameSumSquares g ∈ H := specialFrameSumSquares_mem_polynomialSpace
  let Q : E →L[ℝ] E →L[ℝ] H := polynomialGammaCLM n d
  let u : E := exponentialFlow E hE (t-s) f
  have h := finite_bilinear_interpolation_hasDerivAt E H hE hH Q f t s
  dsimp only at h
  have hdiag : Q u u = polynomialGamma u := polynomialGammaCLM_self u
  have hop : restrictedGenerator H hH (Q u u) + Q u (-(restrictedGenerator E hE u)) +
      Q (-(restrictedGenerator E hE u)) u = (2 : ℝ) • polynomialGamma2 u := by
    exact (congrArg (fun z : H => restrictedGenerator H hH z +
      Q u (-(restrictedGenerator E hE u)) + Q (-(restrictedGenerator E hE u)) u) hdiag).trans
        (polynomialGamma_generator_identity u)
  have hvalue : exponentialFlow H hH s
      (restrictedGenerator H hH (Q u u) + Q u (-(restrictedGenerator E hE u)) +
        Q (-(restrictedGenerator E hE u)) u) =
      (2 : ℝ) • exponentialFlow H hH s (polynomialGamma2 u) := by
    exact (congrArg (fun z : H => exponentialFlow H hH s z) hop).trans
      (OrthogonalFiniteHeatSemigroup.exponentialFlow_map_smul H hH s (2 : ℝ) (polynomialGamma2 u))
  apply (h.congr_deriv hvalue).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun r =>
    congrArg (fun z : H => exponentialFlow H hH r z)
      (polynomialGammaCLM_self (exponentialFlow E hE (t-r) f)).symm)

/-- Actual scalar interpolation derivative after actual finite-space evaluation. -/
theorem polynomialInterpolation_scalar_hasDerivAt {n d : ℕ}
    (f : polynomialSpace n d) (t s : ℝ) (P : SpecialOrthogonal n) :
    HasDerivAt (fun r => (polynomialInterpolation f t r).val P)
      (2 * (exponentialFlow (polynomialSpace n (d+d))
        specialFrameSumSquares_mem_polynomialSpace s
        (polynomialGamma2 (exponentialFlow (polynomialSpace n d)
          specialFrameSumSquares_mem_polynomialSpace (t-s) f))).val P) s := by
  have h := (evaluation (polynomialSpace n (d+d)) P).hasFDerivAt.comp_hasDerivAt s
    (polynomialInterpolation_hasDerivAt f t s)
  simpa only [map_smul, smul_eq_mul] using! h

/-- The two interpolation endpoints have their genuine actual meanings. -/
theorem polynomialInterpolation_zero {n d : ℕ} (f : polynomialSpace n d) (t : ℝ) :
    polynomialInterpolation f t 0 = polynomialGamma
      (exponentialFlow (polynomialSpace n d) specialFrameSumSquares_mem_polynomialSpace t f) := by
  simp only [polynomialInterpolation, sub_zero, exponentialFlow_zero]

theorem polynomialInterpolation_self {n d : ℕ} (f : polynomialSpace n d) (t : ℝ) :
    polynomialInterpolation f t t = exponentialFlow (polynomialSpace n (d+d))
      specialFrameSumSquares_mem_polynomialSpace t (polynomialGamma f) := by
  simp only [polynomialInterpolation, sub_self, exponentialFlow_zero]

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation

import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEnergyEvolution
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup

/-!
# Qualitative convergence of the actual finite-polynomial heat flow

Actual Haar L2 positivity and compactness of the original finite-space supnorm
unit sphere give an actual L2 lower bound for that unchanged norm. Together with
proved actual energy convergence, this yields supnorm convergence on the actual
mean-zero subspace. Actual mean conservation and unitality then give convergence
of every polynomial flow to its literal Haar mean constant. No spectral profile,
universal rate, norm replacement, or convergence premise is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatConvergence
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFiniteHeatProperties OrthogonalPolynomialFunctions
  OrthogonalPolynomialHeatCompatibility OrthogonalPolynomialCoercivity
  SpecialOrthogonalDirichletDefiniteness OrthogonalPolynomialEnergyEvolution
  OrthogonalFiniteHeatSemigroup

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
/-- The special orthogonal group carries the Borel σ-algebra of the Frobenius topology. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
-- Exactly the original four finite-flow norm witnesses.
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

local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- Actual full-space L2 dominates the square of the ORIGINAL pulled-back
sup norm. Its positive constant is obtained from the actual compact unit
sphere, not from an assumed norm-equivalence or spectral profile. -/
theorem exists_positive_l2Energy_norm_sq_lower_bound (n d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : polynomialSpace n d, c * ‖f‖ ^ 2 ≤ l2Energy f.val := by
  rcases subsingleton_or_nontrivial (polynomialSpace n d) with hF | hF
  · let := hF
    refine ⟨1, zero_lt_one, ?_⟩
    intro f
    have hf : f = 0 := Subsingleton.elim _ _
    simpa only [hf, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      l2Energy_nonneg f.val
  · let := hF
    obtain ⟨v, hv⟩ := exists_ne (0 : polynomialSpace n d)
    have hne : (Metric.sphere (0 : polynomialSpace n d) 1).Nonempty :=
      ⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
    obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : polynomialSpace n d) 1).exists_isMinOn
      hne (l2Energy_continuous n d).continuousOn
    have hx0 : x ≠ 0 := by
      intro hz
      have hh := mem_sphere_zero_iff_norm.mp hx
      simp only [hz, norm_zero] at hh
      norm_num at hh
    have hxval : x.val ≠ 0 := by
      intro hz
      exact hx0 (Subtype.ext hz)
    refine ⟨l2Energy x.val, l2Energy_pos x.val hxval, ?_⟩
    intro f
    by_cases hf : f = 0
    · simpa only [hf, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        l2Energy_nonneg f.val
    · let w : polynomialSpace n d := (‖f‖⁻¹ : ℝ) • f
      have hw : w ∈ Metric.sphere (0 : polynomialSpace n d) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hf)
      have hscaled := hmin hw
      change l2Energy x.val ≤ l2Energy ((‖f‖⁻¹ : ℝ) • f).val at hscaled
      rw [l2Energy_smul] at hscaled
      have hm := mul_le_mul_of_nonneg_left hscaled (sq_nonneg ‖f‖)
      have hnorm : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hinv : ‖f‖ ^ 2 * (‖f‖⁻¹ : ℝ) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hnorm, one_pow]
      calc
        l2Energy x.val * ‖f‖ ^ 2 = ‖f‖ ^ 2 * l2Energy x.val := mul_comm _ _
        _ ≤ ‖f‖ ^ 2 * ((‖f‖⁻¹ : ℝ) ^ 2 * l2Energy f.val) := hm
        _ = l2Energy f.val := by rw [← mul_assoc, hinv, one_mul]

/-- Actual mean-zero polynomial heat converges to zero in the unchanged
original finite-space sup norm, using proved energy convergence. -/
theorem polynomialFlow_meanZero_tendsto_zero {n d : ℕ} (f : polynomialMeanZero n d) :
    Tendsto (fun t : ℝ => polynomialFlow n d t f.val) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_positive_l2Energy_norm_sq_lower_bound n d
  have henergy := polynomialFlow_l2Energy_tendsto_zero f
  have hupper : Tendsto (fun t : ℝ =>
      l2Energy (polynomialFlow n d t f.val).val / c) atTop (𝓝 0) := by
    simpa only [zero_div] using henergy.div_const c
  have hsquare : Tendsto (fun t : ℝ => ‖polynomialFlow n d t f.val‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hupper
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hbound (polynomialFlow n d t f.val)
  have hnorm : Tendsto (fun t : ℝ => ‖polynomialFlow n d t f.val‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsquare
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- The literal Haar mean, represented as an actual constant in the same
original degree image. -/
def polynomialHaarConstant {n d : ℕ} (f : polynomialSpace n d) : polynomialSpace n d :=
  haarMeanLinear (polynomialSpace n d) f • ⟨1, polynomialSpace_contains_one n d⟩

theorem polynomialHaarConstant_apply {n d : ℕ} (f : polynomialSpace n d)
    (A : SpecialOrthogonal n) :
    (polynomialHaarConstant f).val A = ∫ B, f.val B ∂probabilityHaar n := by
  change (∫ B, f.val B ∂probabilityHaar n) * 1 = _
  exact mul_one _

/-- Subtracting this actual constant yields actual Haar mean zero. -/
theorem sub_polynomialHaarConstant_mem_meanZero {n d : ℕ} (f : polynomialSpace n d) :
    f - polynomialHaarConstant f ∈ polynomialMeanZero n d := by
  change haarMeanLinear (polynomialSpace n d) (f - polynomialHaarConstant f) = 0
  rw [map_sub]
  have hc : haarMeanLinear (polynomialSpace n d) (polynomialHaarConstant f) =
      haarMeanLinear (polynomialSpace n d) f := by
    change (∫ A, (polynomialHaarConstant f).val A ∂probabilityHaar n) =
      ∫ A, f.val A ∂probabilityHaar n
    simp only [polynomialHaarConstant_apply, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hc, sub_self]

/-- The existing actual polynomial flow fixes that actual Haar constant,
by actual unitality and actual linearity at nonnegative times. -/
theorem polynomialFlow_polynomialHaarConstant {n d : ℕ} (f : polynomialSpace n d)
    (t : ℝ) (ht : 0 ≤ t) :
    polynomialFlow n d t (polynomialHaarConstant f) = polynomialHaarConstant f := by
  change exponentialFlow (polynomialSpace n d) (polynomialStable n d) t
    (haarMeanLinear (polynomialSpace n d) f • ⟨1, polynomialSpace_contains_one n d⟩) =
    haarMeanLinear (polynomialSpace n d) f • ⟨1, polynomialSpace_contains_one n d⟩
  rw [exponentialFlow_map_smul,
    exponentialFlow_one (polynomialSpace n d) (polynomialStable n d)
      (polynomialSpace_contains_one n d) t ht]

/-- Every actual finite-polynomial heat trajectory converges in the original
sup norm to its literal actual Haar mean constant. The conclusion is derived
from the actual mean-zero energy argument, not supplied as a profile. -/
theorem polynomialFlow_tendsto_haarConstant {n d : ℕ} (f : polynomialSpace n d) :
    Tendsto (fun t : ℝ => polynomialFlow n d t f) atTop (𝓝 (polynomialHaarConstant f)) := by
  let g : polynomialMeanZero n d :=
    ⟨f - polynomialHaarConstant f, sub_polynomialHaarConstant_mem_meanZero f⟩
  have h := (polynomialFlow_meanZero_tendsto_zero g).add_const (polynomialHaarConstant f)
  have heq : (fun t : ℝ => polynomialFlow n d t g.val + polynomialHaarConstant f) =ᶠ[atTop]
      (fun t : ℝ => polynomialFlow n d t f) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      polynomialFlow n d t g.val + polynomialHaarConstant f =
          polynomialFlow n d t g.val + polynomialFlow n d t (polynomialHaarConstant f) := by
        rw [polynomialFlow_polynomialHaarConstant f t ht]
      _ = polynomialFlow n d t (g.val + polynomialHaarConstant f) :=
        (exponentialFlow_map_add (polynomialSpace n d) (polynomialStable n d) t
          g.val (polynomialHaarConstant f)).symm
      _ = polynomialFlow n d t f := by dsimp only [g]; rw [sub_add_cancel]
  simpa only [zero_add] using h.congr' heq

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatConvergence

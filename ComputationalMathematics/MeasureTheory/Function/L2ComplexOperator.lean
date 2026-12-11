import ComputationalMathematics.MeasureTheory.Function.L2ComplexCoordinates
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Complex extension of actual real L2 operators

The real and complex L2 spaces retain their existing norms. Real inclusion preserves the
inner product, and exact reconstruction gives the actual L2 norm splitting.
Applying a real bounded operator to both coordinates therefore constructs a
bounded complex-linear operator with the same operator norm. Genuine real
symmetry and positivity transfer to the actual complex operator. No functional
calculus or semigroup instance is assumed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace NumStability.MeasureTheory.Function.L2ComplexOperator

open L2ComplexCoordinates

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual real inclusion preserves the scalar inner product. -/
theorem inner_ofReal (f g : Lp ℝ 2 μ) :
    inner ℂ (L2ComplexCoordinates.ofReal μ f) (L2ComplexCoordinates.ofReal μ g) = (inner ℝ f g : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f,
    Complex.ofRealCLM.coeFn_compLpL g] with a hf hg
  change inner ℂ ((L2ComplexCoordinates.ofReal μ f) a) ((L2ComplexCoordinates.ofReal μ g) a) = (inner ℝ (f a) (g a) : ℂ)
  dsimp only [L2ComplexCoordinates.ofReal] at *
  rw [hf, hg]
  change (g a : ℂ) * (starRingEnd ℂ) (f a : ℂ) = ((g a * f a : ℝ) : ℂ)
  rw [Complex.conj_ofReal, Complex.ofReal_mul]

/-- Exact real and imaginary coordinates of the actual complex L2 pairing. -/
theorem inner_eq_coordinates (f g : Lp ℂ 2 μ) :
    inner ℂ f g =
      ((inner ℝ (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.realPart μ g) +
        inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.imaginaryPart μ g) : ℝ) : ℂ) +
      ((inner ℝ (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.imaginaryPart μ g) -
        inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.realPart μ g) : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← L2ComplexCoordinates.reconstruction μ f, ← L2ComplexCoordinates.reconstruction μ g]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The original complex L2 squared norm is the sum of its original real coordinate squares. -/
theorem norm_sq_eq_coordinates (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ‖L2ComplexCoordinates.realPart μ f‖ ^ 2 + ‖L2ComplexCoordinates.imaginaryPart μ f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_coordinates]
  change (
    ((inner ℝ (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.realPart μ f) +
       inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.imaginaryPart μ f) : ℝ) : ℂ) +
    ((inner ℝ (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.imaginaryPart μ f) -
       inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.realPart μ f) : ℝ) : ℂ) * Complex.I).re = _
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero, real_inner_self_eq_norm_sq]

/-- Actual real inclusion is an isometry for the existing L2 norms. -/
theorem norm_ofReal (f : Lp ℝ 2 μ) : ‖L2ComplexCoordinates.ofReal μ f‖ = ‖f‖ := by
  have h := norm_sq_eq_coordinates μ (L2ComplexCoordinates.ofReal μ f)
  rw [L2ComplexCoordinates.realPart_ofReal, L2ComplexCoordinates.imaginaryPart_ofReal, norm_zero, zero_pow (by decide), add_zero] at h
  nlinarith [norm_nonneg (L2ComplexCoordinates.ofReal μ f), norm_nonneg f]

private def multiplyIScalar : ℂ →L[ℝ] ℂ where
  toFun := fun z => Complex.I * z
  map_add' := fun z w => mul_add Complex.I z w
  map_smul' := by
    intro c z
    change Complex.I * ((c : ℂ) * z) = (c : ℂ) * (Complex.I * z)
    ring
  cont := continuous_const.mul continuous_id

private def multiplyIReal : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  multiplyIScalar.compLpL 2 μ

private theorem multiplyIReal_apply (f : Lp ℂ 2 μ) :
    multiplyIReal μ f = Complex.I • f := by
  apply Lp.ext
  filter_upwards [multiplyIScalar.coeFn_compLpL f,
    Lp.coeFn_smul Complex.I f] with a hm hs
  dsimp only [multiplyIReal] at *
  rw [hm, hs]
  rfl

private theorem scalar_decomposition (z : ℂ) (f : Lp ℂ 2 μ) :
    z • f = z.re • f + z.im • (Complex.I • f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul z f,
    Lp.coeFn_add (z.re • f) (z.im • (Complex.I • f)),
    Lp.coeFn_smul z.re f, Lp.coeFn_smul z.im (Complex.I • f),
    Lp.coeFn_smul Complex.I f] with a hz ha hr hi hI
  rw [hz, ha]
  change z * f a = (z.re • f) a + (z.im • (Complex.I • f)) a
  rw [hr, hi]
  change z * f a = z.re • f a + z.im • ((Complex.I • f) a)
  rw [hI]
  change z * f a = (z.re : ℂ) * f a + (z.im : ℂ) * (Complex.I * f a)
  conv_lhs => rw [← Complex.re_add_im z]
  ring

/-- The real-linear coordinate extension, before proving complex linearity. -/
def extensionReal (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (L2ComplexCoordinates.ofReal μ).comp (T.comp (L2ComplexCoordinates.realPart μ)) +
    (multiplyIReal μ).comp
      ((L2ComplexCoordinates.ofReal μ).comp (T.comp (L2ComplexCoordinates.imaginaryPart μ)))

private theorem extensionReal_apply (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) :
    extensionReal μ T f =
      L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.realPart μ f)) + Complex.I • L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.imaginaryPart μ f)) := by
  exact congrArg (fun v => L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.realPart μ f)) + v)
    (multiplyIReal_apply μ (L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.imaginaryPart μ f))))

private theorem extensionReal_I_smul (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) :
    extensionReal μ T (Complex.I • f) = Complex.I • extensionReal μ T f := by
  simp only [extensionReal_apply, L2ComplexCoordinates.realPart_I_smul, L2ComplexCoordinates.imaginaryPart_I_smul,
    map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

private theorem extensionReal_complex_smul (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (z : ℂ) (f : Lp ℂ 2 μ) :
    extensionReal μ T (z • f) = z • extensionReal μ T f := by
  rw [scalar_decomposition μ z f, map_add, map_smul, map_smul,
    extensionReal_I_smul, ← scalar_decomposition μ z (extensionReal μ T f)]

/-- The actual bounded complex-linear extension on the existing complex L2 space. -/
def complexification (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ where
  toFun := extensionReal μ T
  map_add' := (extensionReal μ T).map_add
  map_smul' := extensionReal_complex_smul μ T
  cont := (extensionReal μ T).continuous

/-- The constructed operator literally acts on the two genuine coordinates. -/
theorem complexification_apply (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) :
    complexification μ T f =
      L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.realPart μ f)) + Complex.I • L2ComplexCoordinates.ofReal μ (T (L2ComplexCoordinates.imaginaryPart μ f)) :=
  extensionReal_apply μ T f

/-- Its real coordinate is the original real operator on the real coordinate. -/
theorem realPart_complexification (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) :
    L2ComplexCoordinates.realPart μ (complexification μ T f) = T (L2ComplexCoordinates.realPart μ f) := by
  rw [complexification_apply, map_add, L2ComplexCoordinates.realPart_ofReal, L2ComplexCoordinates.realPart_I_smul,
    L2ComplexCoordinates.imaginaryPart_ofReal, neg_zero, add_zero]

/-- Its imaginary coordinate is the original real operator on the imaginary coordinate. -/
theorem imaginaryPart_complexification (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) :
    L2ComplexCoordinates.imaginaryPart μ (complexification μ T f) = T (L2ComplexCoordinates.imaginaryPart μ f) := by
  rw [complexification_apply, map_add, L2ComplexCoordinates.imaginaryPart_ofReal, L2ComplexCoordinates.imaginaryPart_I_smul,
    L2ComplexCoordinates.realPart_ofReal, zero_add]

/-- Actual included real data is sent to the actual included real output. -/
theorem complexification_ofReal (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℝ 2 μ) :
    complexification μ T (L2ComplexCoordinates.ofReal μ f) = L2ComplexCoordinates.ofReal μ (T f) := by
  rw [complexification_apply, L2ComplexCoordinates.realPart_ofReal, L2ComplexCoordinates.imaginaryPart_ofReal, map_zero,
    map_zero, smul_zero, add_zero]

/-- True L2 norm splitting gives the sharp pointwise operator bound. -/
theorem norm_complexification_apply_le (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : Lp ℂ 2 μ) : ‖complexification μ T f‖ ≤ ‖T‖ * ‖f‖ := by
  have hr := T.le_opNorm (L2ComplexCoordinates.realPart μ f)
  have hi := T.le_opNorm (L2ComplexCoordinates.imaginaryPart μ f)
  have hr2 : ‖T (L2ComplexCoordinates.realPart μ f)‖ ^ 2 ≤ (‖T‖ * ‖L2ComplexCoordinates.realPart μ f‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hr
  have hi2 : ‖T (L2ComplexCoordinates.imaginaryPart μ f)‖ ^ 2 ≤ (‖T‖ * ‖L2ComplexCoordinates.imaginaryPart μ f‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hi
  have hsum := norm_sq_eq_coordinates μ (complexification μ T f)
  rw [realPart_complexification, imaginaryPart_complexification] at hsum
  have hin := norm_sq_eq_coordinates μ f
  have hscale := congrArg (fun x : ℝ => ‖T‖ ^ 2 * x) hin
  have hsquare : ‖complexification μ T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
    nlinarith only [hr2, hi2, hsum, hscale]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsquare

/-- The extension costs no extra factor in the actual operator norm. -/
theorem norm_complexification_le (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    ‖complexification μ T‖ ≤ ‖T‖ :=
  (complexification μ T).opNorm_le_bound (norm_nonneg _) (norm_complexification_apply_le μ T)

/-- Restricting to included real data gives equality of the actual operator norms. -/
theorem norm_complexification (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    ‖complexification μ T‖ = ‖T‖ := by
  apply le_antisymm (norm_complexification_le μ T)
  apply T.opNorm_le_bound (norm_nonneg _)
  intro f
  have h := (complexification μ T).le_opNorm (L2ComplexCoordinates.ofReal μ f)
  simpa only [complexification_ofReal, norm_ofReal] using h

/-- In particular, genuine real norm contraction implies complex norm contraction. -/
theorem complexification_contraction (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ‖T‖ ≤ 1) (f : Lp ℂ 2 μ) : ‖complexification μ T f‖ ≤ ‖f‖ := by
  calc
    ‖complexification μ T f‖ ≤ ‖T‖ * ‖f‖ := norm_complexification_apply_le μ T f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- Actual real Hermitian symmetry transfers to actual complex Hermitian symmetry. -/
theorem complexification_isSymmetric (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T.IsSymmetric) : (complexification μ T).IsSymmetric := by
  intro f g
  change inner ℂ (complexification μ T f) g = inner ℂ f (complexification μ T g)
  rw [inner_eq_coordinates μ (complexification μ T f) g,
    inner_eq_coordinates μ f (complexification μ T g)]
  simp only [realPart_complexification, imaginaryPart_complexification]
  have hrr : inner ℝ (T (L2ComplexCoordinates.realPart μ f)) (L2ComplexCoordinates.realPart μ g) =
      inner ℝ (L2ComplexCoordinates.realPart μ f) (T (L2ComplexCoordinates.realPart μ g)) :=
    hT (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.realPart μ g)
  have hii : inner ℝ (T (L2ComplexCoordinates.imaginaryPart μ f)) (L2ComplexCoordinates.imaginaryPart μ g) =
      inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (T (L2ComplexCoordinates.imaginaryPart μ g)) :=
    hT (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.imaginaryPart μ g)
  have hri : inner ℝ (T (L2ComplexCoordinates.realPart μ f)) (L2ComplexCoordinates.imaginaryPart μ g) =
      inner ℝ (L2ComplexCoordinates.realPart μ f) (T (L2ComplexCoordinates.imaginaryPart μ g)) :=
    hT (L2ComplexCoordinates.realPart μ f) (L2ComplexCoordinates.imaginaryPart μ g)
  have hir : inner ℝ (T (L2ComplexCoordinates.imaginaryPart μ f)) (L2ComplexCoordinates.realPart μ g) =
      inner ℝ (L2ComplexCoordinates.imaginaryPart μ f) (T (L2ComplexCoordinates.realPart μ g)) :=
    hT (L2ComplexCoordinates.imaginaryPart μ f) (L2ComplexCoordinates.realPart μ g)
  rw [hrr, hii, hri, hir]

/-- Actual real positivity transfers through the genuine real/imaginary inner-product split. -/
theorem complexification_isPositive (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T.IsPositive) : (complexification μ T).IsPositive := by
  refine ⟨complexification_isSymmetric μ T hT.isSymmetric, ?_⟩
  intro f
  change 0 ≤ (inner ℂ (complexification μ T f) f).re
  rw [inner_eq_coordinates]
  simp only [realPart_complexification, imaginaryPart_complexification,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact add_nonneg (hT.re_inner_nonneg_left (L2ComplexCoordinates.realPart μ f))
    (hT.re_inner_nonneg_left (L2ComplexCoordinates.imaginaryPart μ f))


end NumStability.MeasureTheory.Function.L2ComplexOperator

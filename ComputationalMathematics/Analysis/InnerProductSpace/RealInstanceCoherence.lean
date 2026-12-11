import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Coherence of the real and nonnegative-real scalar structures

Definitional identities between scalar structures on `ℝ` and `ℝ≥0` reached along different
instance paths. Multiplication and squaring in `Real.instMonoid` are multiplication in
`Real.instMul`. The normed-space structure of `ℝ` over itself induced by its real
inner-product-space structure equals `NormedField.toNormedSpace`, so both scalar actions are
real multiplication and the Bochner integrals of a real function taken with either structure
coincide. The semiring of `ℝ≥0` is the nonnegative-subtype semiring `Nonneg.semiring`, whose
multiplication, addition and natural powers are computed on the underlying reals. Every
identity holds by `rfl`.
-/
noncomputable section
universe u
open MeasureTheory
open scoped NNReal
namespace NumStability.Analysis.InnerProductSpace.RealInstanceCoherence

/-- Multiplication in `Real.instMonoid` is multiplication in `Real.instMul`. -/
theorem real_monoid_mul (x y : ℝ) :
    @Mul.mul ℝ Real.instMonoid.toMul x y = @Mul.mul ℝ Real.instMul x y := rfl

/-- The square of a real number in the monoid `Real.instMonoid` is its product with itself
in `Real.instMul`. -/
theorem real_monoid_square (x : ℝ) :
    @Pow.pow ℝ ℕ (@NPow.toPow ℝ (@Monoid.toNPow ℝ Real.instMonoid)) x 2 =
      @Mul.mul ℝ Real.instMul x x := by
  exact @pow_two ℝ Real.instMonoid x

/-- The normed-space structure of `ℝ` over itself induced by its real inner-product-space
structure. -/
abbrev innerRealNormedSpace : NormedSpace ℝ ℝ :=
  @InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike _
    (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike)

/-- The inner-product-induced normed-space structure of `ℝ` equals the normed-field structure
`NormedField.toNormedSpace`. -/
theorem real_normedSpace_coherence : innerRealNormedSpace =
    @NormedField.toNormedSpace ℝ Real.normedField := rfl

/-- The scalar action of the inner-product-induced structure is real multiplication. -/
theorem real_inner_smul (x y : ℝ) :
    @SMul.smul ℝ ℝ innerRealNormedSpace.toSMul x y =
      @Mul.mul ℝ Real.instMul x y := rfl

/-- The Bochner integral of a real function is the same whether `ℝ` carries the
inner-product-induced or the normed-field normed-space structure. -/
theorem integral_scalar_coherence {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    @MeasureTheory.integral Ω ℝ Real.normedAddCommGroup innerRealNormedSpace mΩ μ f =
    @MeasureTheory.integral Ω ℝ Real.normedAddCommGroup
      (@NormedField.toNormedSpace ℝ Real.normedField) mΩ μ f := rfl

/-- The semiring structure of `ℝ≥0` is the nonnegative-subtype semiring `Nonneg.semiring`. -/
theorem nnreal_semiring_is_nonneg :
    (inferInstance : Semiring ℝ≥0) = (Nonneg.semiring : Semiring {x : ℝ // 0 ≤ x}) := rfl

/-- Multiplication in `Nonneg.semiring` is real multiplication of the underlying values. -/
theorem nnreal_nonneg_mul (x y : ℝ≥0) :
    (@Mul.mul ℝ≥0 (Nonneg.semiring : Semiring {x : ℝ // 0 ≤ x}).toMul x y).val =
      @Mul.mul ℝ Real.instMul x.val y.val := rfl

/-- Addition in `Nonneg.semiring` is real addition of the underlying values. -/
theorem nnreal_nonneg_add (x y : ℝ≥0) :
    (@Add.add ℝ≥0 (Nonneg.semiring : Semiring {x : ℝ // 0 ≤ x}).toAdd x y).val =
      x.val + y.val := rfl

/-- Natural powers in `Nonneg.semiring` are real powers of the underlying value. -/
theorem nnreal_nonneg_power (x : ℝ≥0) (m : ℕ) :
    (@Pow.pow ℝ≥0 ℕ (@NPow.toPow ℝ≥0 (@Monoid.toNPow ℝ≥0
      (Nonneg.semiring : Semiring {x : ℝ // 0 ≤ x}).toMonoid)) x m).val =
      @Pow.pow ℝ ℕ (@NPow.toPow ℝ (@Monoid.toNPow ℝ Real.instMonoid)) x.val m := rfl

/-- `real_normedSpace_coherence` with every instance written explicitly. -/
theorem real_normedSpace_coherence_explicit :
    @InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike _
      (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike) =
      @NormedField.toNormedSpace ℝ Real.normedField := rfl

/-- `real_inner_smul` with every instance written explicitly. -/
theorem real_inner_smul_explicit (x y : ℝ) :
    @SMul.smul ℝ ℝ
      (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike _
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike)).toSMul x y =
      @Mul.mul ℝ Real.instMul x y := rfl

/-- `integral_scalar_coherence` with every instance written explicitly. -/
theorem integral_scalar_coherence_explicit {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    @MeasureTheory.integral Ω ℝ Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike _
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike)) mΩ μ f =
      @MeasureTheory.integral Ω ℝ Real.normedAddCommGroup
        (@NormedField.toNormedSpace ℝ Real.normedField) mΩ μ f := rfl

end NumStability.Analysis.InnerProductSpace.RealInstanceCoherence

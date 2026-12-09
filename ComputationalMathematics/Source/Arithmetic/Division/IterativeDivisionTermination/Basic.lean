import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Source.Arithmetic.Models.AdditiveUnderflowModel

/-!
# IterativeDivisionTermination Basic

Canonical destination for material split out of
`NumStability.Analysis.IterativeDivision` by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

noncomputable section

namespace NumStability

/-- Residual for testing whether `z` solves `z = x/y`. -/
def iterativeDivision_residual (x y z : ℝ) : ℝ :=
  x - y * z

/-- Full residual accuracy for the quotient equation, stated without division. -/
def iterativeDivision_fullAccuracy (x y z : ℝ) : Prop :=
  y * z = x

theorem iterativeDivision_residual_eq_zero_iff_fullAccuracy {x y z : ℝ} :
    iterativeDivision_residual x y z = 0 ↔
      iterativeDivision_fullAccuracy x y z := by
  unfold iterativeDivision_residual iterativeDivision_fullAccuracy
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem iterativeDivision_fullAccuracy_iff_eq_div {x y z : ℝ} (hy : y ≠ 0) :
    iterativeDivision_fullAccuracy x y z ↔ z = x / y := by
  unfold iterativeDivision_fullAccuracy
  constructor
  · intro h
    have hz : z = (y * z) / y := by
      field_simp [hy]
    calc
      z = (y * z) / y := hz
      _ = x / y := by rw [h]
  · intro h
    rw [h]
    field_simp [hy]

namespace FloatingPointFormat

/-- Rounded product used by the concrete residual test. -/
def iterativeDivision_computedProduct
    (fmt : FloatingPointFormat) (y z : ℝ) : ℝ :=
  fmt.finiteRoundToEvenOp BasicOp.mul y z

/-- Concrete finite round-to-even residual test `fl(x - fl(y*z))`. -/
def iterativeDivision_computedResidual
    (fmt : FloatingPointFormat) (x y z : ℝ) : ℝ :=
  fmt.finiteRoundToEvenOp BasicOp.sub x
    (fmt.iterativeDivision_computedProduct y z)

/-- The executable-looking convergence predicate: the computed residual is
zero.  The theorems below state which hypotheses make this a full-accuracy
certificate. -/
def iterativeDivision_convergenceTest
    (fmt : FloatingPointFormat) (x y z : ℝ) : Prop :=
  fmt.iterativeDivision_computedResidual x y z = 0

theorem iterativeDivision_computedProduct_eq_exact_of_finiteSystem
    {fmt : FloatingPointFormat} {y z : ℝ}
    (hprod : fmt.finiteSystem (y * z)) :
    fmt.iterativeDivision_computedProduct y z = y * z := by
  simpa [iterativeDivision_computedProduct, BasicOp.exact] using
    (fmt.finiteRoundToEvenOp_eq_exact_of_finiteSystem
      (op := BasicOp.mul) (x := y) (y := z)
      (by simpa [BasicOp.exact] using hprod))

theorem iterativeDivision_computedResidual_eq_exact_of_finiteSystem
    {fmt : FloatingPointFormat} {x y z : ℝ}
    (hprod : fmt.finiteSystem (y * z))
    (hres : fmt.finiteSystem (iterativeDivision_residual x y z)) :
    fmt.iterativeDivision_computedResidual x y z =
      iterativeDivision_residual x y z := by
  have hprod_eq :=
    fmt.iterativeDivision_computedProduct_eq_exact_of_finiteSystem
      (y := y) (z := z) hprod
  have hsub :
      fmt.finiteRoundToEvenOp BasicOp.sub x (y * z) = x - y * z := by
    simpa [BasicOp.exact, iterativeDivision_residual] using
      (fmt.finiteRoundToEvenOp_eq_exact_of_finiteSystem
        (op := BasicOp.sub) (x := x) (y := y * z)
        (by simpa [BasicOp.exact, iterativeDivision_residual] using hres))
  rw [iterativeDivision_computedResidual, hprod_eq]
  simpa [iterativeDivision_residual] using hsub

theorem iterativeDivision_convergenceTest_iff_fullAccuracy_of_exact_residual_path
    {fmt : FloatingPointFormat} {x y z : ℝ}
    (hprod : fmt.finiteSystem (y * z))
    (hres : fmt.finiteSystem (iterativeDivision_residual x y z)) :
    fmt.iterativeDivision_convergenceTest x y z ↔
      iterativeDivision_fullAccuracy x y z := by
  unfold iterativeDivision_convergenceTest
  rw [fmt.iterativeDivision_computedResidual_eq_exact_of_finiteSystem hprod hres]
  exact iterativeDivision_residual_eq_zero_iff_fullAccuracy

theorem iterativeDivision_convergenceTest_iff_eq_div_of_exact_residual_path
    {fmt : FloatingPointFormat} {x y z : ℝ}
    (hy : y ≠ 0)
    (hprod : fmt.finiteSystem (y * z))
    (hres : fmt.finiteSystem (iterativeDivision_residual x y z)) :
    fmt.iterativeDivision_convergenceTest x y z ↔ z = x / y := by
  rw [fmt.iterativeDivision_convergenceTest_iff_fullAccuracy_of_exact_residual_path
    hprod hres]
  exact iterativeDivision_fullAccuracy_iff_eq_div hy

/-- Converse normal-branch result: if full accuracy has already been achieved,
then the normal-branch residual computation returns zero and the
convergence test terminates. -/
theorem iterativeDivision_convergenceTest_of_fullAccuracy_additive_model_normal_branch
    {fmt : FloatingPointFormat} {x y z delta : ℝ}
    (hmodel :
      additiveUnderflowModelWitness
        (fmt.iterativeDivision_computedResidual x y z)
        (iterativeDivision_residual x y z)
        fmt.unitRoundoff fmt.gradualUnderflowEtaBound delta 0)
    (hfull : iterativeDivision_fullAccuracy x y z) :
    fmt.iterativeDivision_convergenceTest x y z := by
  rcases hmodel with ⟨hvalue, _hdelta, _hetaBound, _hbranch⟩
  have hres : iterativeDivision_residual x y z = 0 :=
    iterativeDivision_residual_eq_zero_iff_fullAccuracy.2 hfull
  unfold iterativeDivision_convergenceTest
  unfold additiveErrorWitness at hvalue
  rw [hres] at hvalue
  simpa using hvalue

end FloatingPointFormat
end NumStability

end

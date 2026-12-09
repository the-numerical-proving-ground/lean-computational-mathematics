import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.OuterProduct
import ComputationalMathematics.Analysis.Error.Measures.ScalarDefinitions
import ComputationalMathematics.Analysis.FiniteProbability
import ComputationalMathematics.Analysis.FloatingPointArithmetic.Format
import ComputationalMathematics.Analysis.FloatingPointArithmetic.NearestRoundingError
import ComputationalMathematics.Analysis.FloatingPointArithmetic.Rounding
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.Stability
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.Analysis.Summation.Signs
import ComputationalMathematics.FloatingPoint.Model

namespace NumStability

/-!
# Rounding under bounded sine perturbations

Threshold and spacing results for variable input, amplitude, and frequency.

-/

/-- A sine perturbation with arbitrary amplitude and frequency. -/
noncomputable def increasingPrecisionSinExample (x a b : ℝ) : ℝ :=
  x + a * Real.sin (b * x)
/-- The sine-example perturbation has magnitude at most the amplitude. -/
theorem increasingPrecisionSinExample_perturbation_abs_le
    (x a b : ℝ) :
    |increasingPrecisionSinExample x a b - x| ≤ |a| := by
  rw [show increasingPrecisionSinExample x a b - x =
      a * Real.sin (b * x) by
    simp [increasingPrecisionSinExample]]
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one (b * x))
/-- If a finite value is strictly closer to the source than every other finite
value, the finite round-to-even selector returns it.  This is a compact
certificate interface for plateau-style examples. -/
theorem finiteRoundToEven_eq_of_strict_closest
    {fmt : FloatingPointFormat} {source base : ℝ}
    (hbase : fmt.finiteSystem base)
    (hstrict : ∀ z : ℝ, fmt.finiteSystem z → z ≠ base →
      |source - base| < |source - z|) :
    fmt.finiteRoundToEven source = base := by
  have hround := fmt.finiteRoundToEven_nearestRoundingToFinite source
  by_contra hne
  have hfin : fmt.finiteSystem (fmt.finiteRoundToEven source) :=
    FloatingPointFormat.nearestRoundingIn_mem hround
  have hlt :=
    hstrict (fmt.finiteRoundToEven source) hfin hne
  have hle :=
    FloatingPointFormat.nearestRoundingIn_minimal hround hbase
  linarith
/-- A spacing certificate for the sine example. If the base point `x`
is finite and every other finite-format number is more than twice the amplitude
away from `x`, then rounding `x + a*sin(b*x)` returns `x`. -/
theorem increasingPrecisionSinExample_finiteRoundToEven_eq_base_of_two_abs_scale_lt_spacing
    (fmt : FloatingPointFormat) {x a b : ℝ}
    (hxfin : fmt.finiteSystem x)
    (hspacing : ∀ z : ℝ, fmt.finiteSystem z → z ≠ x →
      2 * |a| < |z - x|) :
    fmt.finiteRoundToEven (increasingPrecisionSinExample x a b) = x := by
  apply finiteRoundToEven_eq_of_strict_closest hxfin
  intro z hz hzx
  have hpert :=
    increasingPrecisionSinExample_perturbation_abs_le x a b
  have htri :
      |z - x| ≤
        |z - increasingPrecisionSinExample x a b| +
          |increasingPrecisionSinExample x a b - x| := by
    calc
      |z - x| =
          |(z - increasingPrecisionSinExample x a b) +
            (increasingPrecisionSinExample x a b - x)| := by ring_nf
      _ ≤ |z - increasingPrecisionSinExample x a b| +
            |increasingPrecisionSinExample x a b - x| := abs_add_le _ _
  have hsep := hspacing z hz hzx
  have hsrcz_gt_z : |a| < |z - increasingPrecisionSinExample x a b| := by
    linarith
  have hsrcz_gt : |a| < |increasingPrecisionSinExample x a b - z| := by
    simpa [abs_sub_comm] using hsrcz_gt_z
  exact lt_of_le_of_lt hpert hsrcz_gt
end NumStability

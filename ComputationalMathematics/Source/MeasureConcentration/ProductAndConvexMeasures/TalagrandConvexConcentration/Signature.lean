import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Basic

/-!
# Talagrand's concentration inequality for convex Lipschitz functions

There is one absolute constant `C > 0` such that for every `n ≥ 1`, all independent real
random variables `X₁, …, Xₙ` with `|Xᵢ| ≤ 1` almost surely, and every convex function `f` on
the cube `[-1,1]ⁿ` that is Lipschitz for the Euclidean distance, with `Z = (X₁, …, Xₙ)`:
coordinatewise clipping into `[-1,1]` leaves `Z` unchanged almost surely, `f(clip Z)` is
integrable, and `‖f(clip Z) - E f(clip Z)‖_{ψ₂} ≤ C ‖f‖_Lip`. Here `f` is defined on the cube
only, clipping supplies a point of the cube for every outcome, and `‖f‖_Lip` is the optimal
nonnegative Lipschitz constant of `f` on the cube.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.TalagrandConvexConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Vector (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The cube `[-1,1]ⁿ` as a subset of `ℝⁿ`. -/
def cubeSet (n : ℕ) : Set (Vector n) := {x | ∀ i, |x i| ≤ 1}
/-- The cube `[-1,1]ⁿ` as a type, with the restricted Euclidean metric. -/
abbrev Cube (n : ℕ) := {x : Vector n // x ∈ cubeSet n}

/-- Convexity of a function on the cube: `f(a x + b y) ≤ a f(x) + b f(y)` whenever
`a, b ≥ 0` and `a + b = 1`. -/
def IntrinsicConvex {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∀ (x y z : Cube n) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : Vector n) = a • (x : Vector n) + b • (y : Vector n) →
    f z ≤ a * f x + b * f y

/-- Coordinatewise clipping of a vector into `[-1,1]`. -/
def clipVector {n : ℕ} (x : Vector n) : Vector n :=
  WithLp.toLp 2 (fun i => min 1 (max (-1) (x i)))

/-- Coordinatewise clipping, viewed as a map into the cube. -/
def clipCube {n : ℕ} (x : Vector n) : Cube n :=
  ⟨clipVector x, by
    intro i
    change |min 1 (max (-1) (x i))| ≤ 1
    exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩

/-- Talagrand's inequality: `ψ₂` concentration with one absolute constant for convex Lipschitz
functions on the cube of independent coordinates bounded by `1` almost surely. -/
def talagrandConvexConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) →
      ∀ f : Cube n → ℝ, IntrinsicConvex f →
        (nonnegativeAdmissible f).Nonempty →
        let Z : Ω → Vector n := fun ω => WithLp.toLp 2 (fun i => X i ω)
        let Y : Ω → ℝ := fun ω => f (clipCube (Z ω))
        (∀ᵐ ω ∂μ, (clipCube (Z ω) : Vector n) = Z ω) ∧
        Integrable Y μ ∧
        PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f))

end NumStability.HDP.Contract.TalagrandConvexConcentration

import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concentration on the continuous unit cube

Let `X` be a random vector in `ℝⁿ` whose law is the uniform measure on the unit cube
`[0,1]ⁿ` (the product of Lebesgue measures on `[0,1]`), and let `f` be a Lipschitz function
defined on the cube itself, with the Euclidean distance. Write `clip` for coordinatewise
clipping into `[0,1]`. Then `clip X = X` almost surely, `f (clip X)` is integrable, and its
centered version is sub-Gaussian with `ψ₂` norm at most `C ‖f‖_Lip`, where `‖f‖_Lip` is the
optimal nonnegative Lipschitz constant of `f` on the cube (possibly zero). One absolute
constant `C > 0` serves every dimension `n`, including `n = 0`, where the cube is a point.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.ContinuousCubeConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ` with its `L²` norm. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed unit cube `[0,1]ⁿ` as a subset of Euclidean space. -/
def cubeSet (n : ℕ) : Set (Euclidean n) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The unit cube as a type, with the restricted Euclidean metric. -/
abbrev Cube (n : ℕ) := {x : Euclidean n // x ∈ cubeSet n}

/-- The uniform law on the unit cube: the product of the Lebesgue measures on `[0,1]`,
transported to Euclidean space. -/
def uniformCubeLaw (n : ℕ) : Measure (Euclidean n) :=
  (Measure.pi (fun _ : Fin n =>
    (volume : Measure ℝ).restrict (Set.Icc 0 1))).map (WithLp.toLp 2)

/-- Coordinatewise clipping of a vector into the interval `[0,1]`. -/
def clipVector {n : ℕ} (x : Euclidean n) : Euclidean n :=
  WithLp.toLp 2 (fun i => max 0 (min 1 (x i)))

/-- Coordinatewise clipping, viewed as a map into the cube. -/
def clipCube {n : ℕ} (x : Euclidean n) : Cube n :=
  ⟨clipVector x, by
    intro i
    change 0 ≤ max 0 (min 1 (x i)) ∧ max 0 (min 1 (x i)) ≤ 1
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- The optimal Lipschitz constant of a function on the cube: the infimum of its
nonnegative Lipschitz constants for the Euclidean distance. -/
def optimalLipschitzNorm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  sInf (nonnegativeAdmissible f)

/-- There is one constant `C > 0` such that, in every dimension, for every random vector `X`
with the uniform law on the cube and every Lipschitz function `f` on the cube:
`clipCube X = X` almost surely, `f (clipCube X)` is integrable, and its centered version is
sub-Gaussian with `ψ₂` norm at most `C` times the optimal Lipschitz constant of `f`. -/
def continuousCubeConcentrationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Euclidean n), Measurable X → HasLaw X (uniformCubeLaw n) P →
      ∀ f : Cube n → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (clipCube (X ω))
        (∀ᵐ ω ∂P, (clipCube (X ω) : Euclidean n) = X ω) ∧
        Integrable Y P ∧
        IsSubGaussian P (fun ω => Y ω - ∫ η, Y η ∂P) ∧
        PsiTwoNorm P (fun ω => Y ω - ∫ η, Y η ∂P) ≤
          ENNReal.ofReal (C * optimalLipschitzNorm f)

end NumStability.HDP.Contract.ContinuousCubeConcentration

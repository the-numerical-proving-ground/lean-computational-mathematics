import ComputationalMathematics.MeasureTheory.Measure.MinkowskiContent.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean isoperimetric inequality for neighborhoods and Minkowski content

In `ℝⁿ` with Lebesgue measure, `n ≥ 1`, every subset `A` of finite outer volume
(measurable or not, bounded or not) has an equal-volume comparison set `B`: the
empty set when `A` has outer volume zero, and otherwise a closed ball of positive
radius with arbitrary center. Every such `B` satisfies, for every `ε > 0`,
`vol(B_ε) ≤ vol(A_ε)` for the closed `ε`-neighborhoods
`A_ε = {x | ∃ y ∈ A, ‖x - y‖ ≤ ε}`, and the lower outer Minkowski content of `B` is
at most that of `A`. The comparison set does not depend on `ε`, and no
neighborhood comparison is assumed.

The statement also gives the content of the empty set (zero) and of a closed ball
of radius `r > 0` (`n · vol(B(0,1)) · r^(n-1)`, in particular `2` in dimension one).
The boundary measure used here is the lower outer Minkowski content with values in
`[0, ∞]`; it is not identified with Hausdorff measure of the boundary or with
perimeter.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.HDP.Contract.EuclideanIsoperimetricInequality

/-- Euclidean space `ℝⁿ`, with its Lebesgue volume. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed `ε`-neighborhood `{x | ∃ y ∈ A, ‖x - y‖ ≤ ε}` of a set in `ℝⁿ`: the
general metric neighborhood `closedRadiusNeighborhood` specialized to Euclidean
space. -/
noncomputable abbrev closedNeighborhood (n : ℕ) (A : Set (Euclidean n))
    (epsilon : ℝ) : Set (Euclidean n) :=
  NumStability.HDP.Metric.closedRadiusNeighborhood A epsilon

/-- Lower outer Minkowski content in `[0, ∞]`: the lower limit, as `ε → 0⁺`, of
`(vol(A_ε) - vol(A)) / ε` with truncated subtraction and outer volume. Neighborhood
volumes and the content may be infinite. -/
noncomputable abbrev lowerOuterContent (n : ℕ) (A : Set (Euclidean n)) : ℝ≥0∞ :=
  NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent volume A

/-- `B` is an equal-volume comparison set for `A`: `vol B = vol A`, and `B` is empty
when `vol A = 0` and a closed ball of positive radius when `vol A > 0`. -/
def comparison (n : ℕ) (A B : Set (Euclidean n)) : Prop :=
  volume B = volume A ∧
    ((volume A = 0 ∧ B = ∅) ∨
      (0 < volume A ∧ ∃ z : Euclidean n, ∃ r : ℝ,
        0 < r ∧ B = _root_.Metric.closedBall z r))

/-- In every dimension `n ≥ 1`: the content of the empty set is zero, the content of
a closed ball of radius `r > 0` is `n · vol(B(0,1)) · r^(n-1)`, and every set of
finite outer volume has a comparison set, while every comparison set has
neighborhoods of no larger volume at each `ε > 0` and no larger lower outer
Minkowski content. In dimension one a closed ball of positive radius has content
`2`. -/
def Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    lowerOuterContent n ∅ = 0 ∧
    (∀ (z : Euclidean n) (r : ℝ), 0 < r →
      lowerOuterContent n (_root_.Metric.closedBall z r) =
        (n : ℝ≥0∞) * volume (_root_.Metric.closedBall (0 : Euclidean n) 1) *
          ENNReal.ofReal r ^ (n - 1)) ∧
    (∀ A : Set (Euclidean n), volume A ≠ ∞ →
      (∃ B : Set (Euclidean n), comparison n A B) ∧
      (∀ B : Set (Euclidean n), comparison n A B →
        (∀ epsilon : ℝ, 0 < epsilon →
          volume (closedNeighborhood n B epsilon) ≤
            volume (closedNeighborhood n A epsilon)) ∧
        lowerOuterContent n B ≤ lowerOuterContent n A))) ∧
  (∀ (z : Euclidean 1) (r : ℝ), 0 < r →
    lowerOuterContent 1 (_root_.Metric.closedBall z r) = 2)

end NumStability.HDP.Contract.EuclideanIsoperimetricInequality

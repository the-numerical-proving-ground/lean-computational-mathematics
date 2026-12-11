import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# From neighborhood comparison to Minkowski content comparison

In `ℝⁿ`, `n ≥ 1`, let `A` have finite outer volume and let `B` be an equal-volume
comparison set: empty if `vol A = 0`, and a closed ball of positive radius if
`vol A > 0`. If the closed `ε`-neighborhoods satisfy `vol(B_ε) ≤ vol(A_ε)` for all
`ε > 0`, then the lower outer Minkowski content of `B` is at most that of `A`. The
content of the empty set is zero and the content of a closed ball of radius `r > 0`
is `n · vol(B(0,1)) · r^(n-1)`.

The neighborhood comparison is a hypothesis; the unconditional isoperimetric
inequality is not part of this statement. The content is not identified with
Hausdorff measure of the boundary or with perimeter.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.HDP.Contract.NeighborhoodMinkowskiContent

/-- Euclidean space `ℝⁿ`, with its Lebesgue volume. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed `ε`-neighborhood `{x | ∃ y ∈ A, ‖x - y‖ ≤ ε}` of an arbitrary, possibly
nonmeasurable, set. -/
def closedNeighborhood (n : ℕ) (A : Set (Euclidean n))
    (epsilon : ℝ) : Set (Euclidean n) :=
  {x | ∃ y ∈ A, ‖x - y‖ ≤ epsilon}

/-- Lower outer Minkowski content in `[0, ∞]`: the lower limit, as `ε → 0⁺`, of
`(vol(A_ε) - vol(A)) / ε` with truncated subtraction and outer volume. Neighborhood
volumes and the content may be infinite. -/
noncomputable def lowerOuterContent (n : ℕ) (A : Set (Euclidean n)) : ℝ≥0∞ :=
  Filter.liminf
    (fun epsilon : ℝ =>
      (volume (closedNeighborhood n A epsilon) - volume A) / ENNReal.ofReal epsilon)
    (nhdsWithin 0 (Ioi 0))

/-- `B` is an equal-volume comparison set for `A`: empty when `vol A = 0`, and a
closed ball of positive radius when `vol A > 0`. It does not depend on a
neighborhood radius. -/
def comparison (n : ℕ) (A B : Set (Euclidean n)) : Prop :=
  volume B = volume A ∧
    ((volume A = 0 ∧ B = ∅) ∨
      (0 < volume A ∧ ∃ z : Euclidean n, ∃ r : ℝ,
        0 < r ∧ B = Metric.closedBall z r))

/-- In every dimension `n ≥ 1`: the content of the empty set and of closed balls, and,
for every set of finite outer volume and every comparison set, the implication from
the neighborhood-volume comparison at all radii `ε > 0` to the comparison of lower
outer Minkowski contents. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    lowerOuterContent n ∅ = 0 ∧
    (∀ (z : Euclidean n) (r : ℝ), 0 < r →
      lowerOuterContent n (Metric.closedBall z r) =
        (n : ℝ≥0∞) * volume (Metric.closedBall (0 : Euclidean n) 1) *
          ENNReal.ofReal r ^ (n - 1)) ∧
    (∀ A B : Set (Euclidean n), volume A ≠ ∞ → comparison n A B →
      (∀ epsilon : ℝ, 0 < epsilon →
        volume (closedNeighborhood n B epsilon) ≤
          volume (closedNeighborhood n A epsilon)) →
      lowerOuterContent n B ≤ lowerOuterContent n A)

end NumStability.HDP.Contract.NeighborhoodMinkowskiContent

import ComputationalMathematics.HDP.Metric.LipschitzConstants

/-!
# Lipschitz constants and the optimal Lipschitz constant

For a map `f` between metric spaces, `realAdmissible f` is the set of all real `L`
with `d(f x, f y) ≤ L d(x, y)` for all `x, y`, and `nonnegativeAdmissible f` is the set
of such `L ≥ 0`. One set is nonempty iff the other is. If `f` is Lipschitz, the
infimum of the nonnegative constants is attained, and it is at most one iff
`d(f x, f y) ≤ d(x, y)` for all `x, y`. On a domain with at most one point this
infimum is zero, and on a domain with at least two points the two sets coincide.
Nothing is asserted about the infimum for maps that are not Lipschitz.
-/
noncomputable section
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.LipschitzConstants

universe u v

/-- For every map between metric spaces: real and nonnegative Lipschitz constants
exist together; for a Lipschitz map the infimum of the nonnegative constants is the
least such constant, and it is at most one iff the map does not increase distances;
the infimum is zero on a subsingleton domain; and the real and nonnegative constants
coincide on a nontrivial domain. -/
def optimalLipschitzConstantStatement : Prop :=
  ∀ (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β] (f : α → β),
    ((realAdmissible f).Nonempty ↔ (nonnegativeAdmissible f).Nonempty) ∧
    ((realAdmissible f).Nonempty →
      IsLeast (nonnegativeAdmissible f) (sInf (nonnegativeAdmissible f)) ∧
        (sInf (nonnegativeAdmissible f) ≤ 1 ↔
          ∀ x y : α, dist (f x) (f y) ≤ dist x y)) ∧
    (Subsingleton α → sInf (nonnegativeAdmissible f) = 0) ∧
    (Nontrivial α → realAdmissible f = nonnegativeAdmissible f)

end NumStability.HDP.Contract

import ComputationalMathematics.HDP.Metric.Hamming.Basic

/-!
# The normalized Hamming cube as a metric probability space

For `n ≥ 1`, the normalized Hamming distance `d(x, y) = #{i | xᵢ ≠ yᵢ} / n` on
`{0,1}ⁿ` is a metric with values in `[0, 1]`: it is nonnegative, vanishes exactly on
the diagonal, is symmetric and satisfies the triangle inequality. The uniform law
on the cube is a probability measure for which every subset `A` is measurable with
probability `|A| / 2ⁿ`.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.HammingCubeMetricProbabilitySpace
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming

/-- For `n ≥ 1`: the normalized Hamming distance is a metric equal to the fraction of
differing coordinates and bounded by one, the uniform law is a probability measure,
and every subset is measurable with probability `|A| / 2ⁿ`. -/
def hammingCubeMetricProbabilityStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ x y : BinaryWord n, 0 ≤ normalizedDistance x y ∧
      (normalizedDistance x y = 0 ↔ x = y) ∧
      normalizedDistance x y = normalizedDistance y x) ∧
    (∀ x y z : BinaryWord n,
      normalizedDistance x z ≤ normalizedDistance x y + normalizedDistance y z) ∧
    (∀ x y : BinaryWord n,
      normalizedDistance x y =
        ((Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card : ℝ) / (n : ℝ) ∧
      normalizedDistance x y ≤ 1) ∧
    IsProbabilityMeasure (cubeUniformLaw n) ∧
    ∀ A : Set (BinaryWord n), MeasurableSet A ∧
      (cubeUniformLaw n).real A = (Nat.card A : ℝ) / (2 : ℝ) ^ n

end NumStability.HDP.Contract.HammingCubeMetricProbabilitySpace

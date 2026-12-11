import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Uniform
import Mathlib.InformationTheory.Hamming

/-!
# The symmetric group as a metric probability space

For `n ≥ 1`, the symmetric group of `Fin n` has `n!` elements, the normalized Hamming
distance `d(p, q) = #{i | p i ≠ q i} / n` is a metric on it, and the uniform measure,
with every subset measurable, is a probability measure giving each subset `A`
probability `|A| / n!`, both in `[0, ∞]` and as a real number.
-/
noncomputable section
namespace NumStability.HDP.Contract.SymmetricGroupMetricProbabilitySpace
open MeasureTheory Equiv
open scoped ENNReal

/-- The number of points of `Fin n` at which two permutations differ. -/
def disagreementCount {n : ℕ} (p q : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => p i ≠ q i)).card

/-- The normalized Hamming distance between permutations: the fraction of points at
which they differ. -/
def normalizedDistance {n : ℕ} (p q : Perm (Fin n)) : ℝ :=
  (disagreementCount p q : ℝ) / (n : ℝ)

/-- For `n ≥ 1`: the symmetric group has `n!` elements, the normalized Hamming distance
is a metric on it, and the uniform measure on all subsets is a probability measure
with `P(A) = |A| / n!`. -/
def symmetricGroupMetricProbabilityStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    letI : MeasurableSpace (Perm (Fin n)) := ⊤
    let μ : Measure (Perm (Fin n)) := Measure.uniformOfFinset (Finset.univ : Finset (Perm (Fin n)))
    Fintype.card (Perm (Fin n)) = n.factorial ∧
    (∀ p q : Perm (Fin n), 0 ≤ normalizedDistance p q) ∧
    (∀ p q : Perm (Fin n), normalizedDistance p q = 0 ↔ p = q) ∧
    (∀ p q : Perm (Fin n), normalizedDistance p q = normalizedDistance q p) ∧
    (∀ p q r : Perm (Fin n), normalizedDistance p r ≤
      normalizedDistance p q + normalizedDistance q r) ∧
    IsProbabilityMeasure μ ∧
    (∀ A : Set (Perm (Fin n)), MeasurableSet A ∧
      μ A = (Nat.card A : ℝ≥0∞) / (n.factorial : ℝ≥0∞) ∧
      μ.real A = (Nat.card A : ℝ) / (n.factorial : ℝ))

end NumStability.HDP.Contract.SymmetricGroupMetricProbabilitySpace

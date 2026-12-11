import ComputationalMathematics.HDP.Probability.FiniteUniform
import Mathlib.Data.Fintype.Perm
import Mathlib.InformationTheory.Hamming

/-!
# The normalized Hamming geometry and uniform law of finite permutations

The carrier is the existing `Equiv.Perm (Fin n)`. Every subset has probability
its cardinality divided by n!, and the distance is the fraction of input
positions on which two permutations disagree. No scalar Lipschitz-infimum
convention is selected here.
-/
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal
namespace NumStability.HDP.Metric.Permutation
open NumStability.HDP.Probability

/-- The full measurable structure on the finite permutation carrier. -/
instance permutationMeasurableSpace (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤
instance permutationMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Uniform probability on all permutations, also for the empty symbol set. -/
def uniformLaw (n : ℕ) : Measure (Perm (Fin n)) := FiniteUniform.law (Perm (Fin n))

instance uniformLaw_probability (n : ℕ) : IsProbabilityMeasure (uniformLaw n) := by
  unfold uniformLaw
  infer_instance

/-- Every event has exactly its cardinality divided by n!. -/
theorem uniform_apply (n : ℕ) (A : Set (Perm (Fin n))) :
    uniformLaw n A = (Nat.card A : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  simpa only [uniformLaw, Fintype.card_perm, Fintype.card_fin] using
    FiniteUniform.law_apply (Perm (Fin n)) A

/-- The fraction of positions on which permutations disagree. -/
def normalizedDistance {n : ℕ} (p q : Perm (Fin n)) : ℝ :=
  (hammingDist p q : ℝ) / (n : ℝ)

end NumStability.HDP.Metric.Permutation

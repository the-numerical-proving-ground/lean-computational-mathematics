import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.SymmetricGroupMetricProbabilitySpace.Signature
import ComputationalMathematics.HDP.Metric.Permutation.Basic
import Mathlib.Tactic

/-!
# Proof that the symmetric group is a metric probability space

The metric properties of the normalized Hamming distance between permutations
follow from those of the Hamming distance between the underlying functions, and the
probability of a subset is computed from the uniform measure on the finite group.
-/

noncomputable section

namespace NumStability.HDP.Contract.SymmetricGroupMetricProbabilitySpace

open MeasureTheory Equiv
open scoped ENNReal

theorem contract : symmetricGroupMetricProbabilityStatement := by
  classical
  intro n hn
  let : MeasurableSpace (Perm (Fin n)) := ⊤
  let μ : Measure (Perm (Fin n)) := Measure.uniformOfFinset (Finset.univ : Finset (Perm (Fin n)))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨by simp only [Fintype.card_perm, Fintype.card_fin], ?_, ?_, ?_, ?_,
    NumStability.HDP.Probability.FiniteUniform.law_probability (Perm (Fin n)), ?_⟩
  · intro p q
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro p q
    constructor
    · intro h
      have hnum : (hammingDist (fun i => p i) (fun i => q i) : ℝ) = 0 := by
        simpa only [zero_mul] using! (div_eq_iff hn0).mp h
      have hz : hammingDist (fun i => p i) (fun i => q i) = 0 := by
        exact_mod_cast hnum
      have hfun := hammingDist_eq_zero.mp hz
      exact Equiv.ext (fun i => congrFun hfun i)
    · rintro rfl
      simp [normalizedDistance, disagreementCount]
  · intro p q
    change (hammingDist (fun i => p i) (fun i => q i) : ℝ) / (n : ℝ) =
      (hammingDist (fun i => q i) (fun i => p i) : ℝ) / (n : ℝ)
    rw [hammingDist_comm]
  · intro p q r
    have hh : (hammingDist (fun i => p i) (fun i => r i) : ℝ) ≤
        (hammingDist (fun i => p i) (fun i => q i) : ℝ) +
          (hammingDist (fun i => q i) (fun i => r i) : ℝ) := by
      exact_mod_cast hammingDist_triangle (fun i => p i) (fun i => q i) (fun i => r i)
    calc
      normalizedDistance p r =
          (hammingDist (fun i => p i) (fun i => r i) : ℝ) / (n : ℝ) := rfl
      _ ≤ ((hammingDist (fun i => p i) (fun i => q i) : ℝ) +
          (hammingDist (fun i => q i) (fun i => r i) : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hh (Nat.cast_nonneg n)
      _ = normalizedDistance p q + normalizedDistance q r := by
        rw [add_div]
        rfl
  · intro A
    have hA : μ A = (Nat.card A : ℝ≥0∞) / (n.factorial : ℝ≥0∞) :=
      NumStability.HDP.Metric.Permutation.uniform_apply n A
    refine ⟨MeasurableSpace.measurableSet_top, hA, ?_⟩
    change (μ A).toReal = (Nat.card A : ℝ) / (n.factorial : ℝ)
    rw [hA, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast]

end NumStability.HDP.Contract.SymmetricGroupMetricProbabilitySpace


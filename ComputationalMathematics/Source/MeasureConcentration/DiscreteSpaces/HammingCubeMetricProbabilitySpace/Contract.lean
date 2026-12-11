import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.HammingCubeMetricProbabilitySpace.Signature

/-!
# Proof that the normalized Hamming cube is a metric probability space

The metric properties follow from those of the Hamming distance after division by
`n`, and the probability of a subset is computed from the uniform measure on the
finite cube.
-/
noncomputable section
open MeasureTheory
namespace NumStability.HDP.Contract.HammingCubeMetricProbabilitySpace
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming

/-- The normalized Hamming distance on `{0,1}ⁿ`, `n ≥ 1`, is a metric bounded by one,
and the uniform law assigns each subset its normalized cardinality. -/
theorem hamming_cube_metric_probability : hammingCubeMetricProbabilityStatement := by
  intro n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, inferInstance, ?_⟩
  · intro x y
    refine ⟨div_nonneg (by positivity) hnR.le, ?_, ?_⟩
    · simp [normalizedDistance, div_eq_zero_iff, ne_of_gt hnR, hammingDist_eq_zero]
    · simp [normalizedDistance, hammingDist_comm]
  · intro x y z
    change (hammingDist x z : ℝ) / (n : ℝ) ≤
      (hammingDist x y : ℝ) / (n : ℝ) + (hammingDist y z : ℝ) / (n : ℝ)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle x y z) hnR.le
  · intro x y
    refine ⟨rfl, ?_⟩
    apply (div_le_one hnR).2
    have h : hammingDist x y ≤ n := by
      simpa using (hammingDist_le_card_fintype (x := x) (y := y))
    exact_mod_cast h
  · intro A
    refine ⟨(Set.toFinite A).measurableSet, ?_⟩
    change (cubeUniformLaw n A).toReal = (Nat.card A : ℝ) / (2 : ℝ) ^ n
    rw [uniform_apply]
    simp [ENNReal.toReal_div, ENNReal.toReal_pow]

end NumStability.HDP.Contract.HammingCubeMetricProbabilitySpace

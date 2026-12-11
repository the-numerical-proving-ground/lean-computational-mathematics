import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.BoundedIsotropicRowsSingularValues.Signature
import ComputationalMathematics.HDP.Matrix.BoundedIsotropicRows

/-!
# Extreme singular values of matrices with bounded isotropic rows: proof

The constants come from the two-sided singular-value bound for independent bounded isotropic
rows. Every positive column dimension, every row count, independent rows with arbitrary laws
and nonzero means, and the joint event for both extreme singular values are covered.
Integrability of each row and of its rank-one matrix follows from the almost-sure bound on
`‖Xᵢ‖`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.BoundedIsotropicRowsSingularValues
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.CenteredRankOneVariance
/-- Real square matrices as a normed space with the entrywise norm. -/
local instance realNS (n : ℕ) : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (Mat n) := borel _
/-- The σ-algebra on real square matrices is the Borel σ-algebra of their topology. -/
local instance realBS (n : ℕ) : BorelSpace (Mat n) := ⟨rfl⟩

/-- Integrability of the rows and the two-sided bound on the extreme singular values with
absolute constants. -/
theorem contract : Statement.{u} := by
  obtain ⟨C, c, hC, hc, htail⟩ :=
    NumStability.HDP.Matrix.BoundedIsotropicRows.exists_independent_bounded_isotropic_singular_band
  refine ⟨C, c, hC, hc, ?_⟩
  intro k m Ω _ P _ Xi hXi hind K hK hiso hb
  refine ⟨?_, ?_⟩
  · intro i
    have hi : Integrable (Xi i) P :=
      (integrable_const (K * Real.sqrt (k + 1 : ℝ))).mono' (hXi i).aestronglyMeasurable (hb i)
    have hb2 : ∀ᵐ o ∂P, ‖Xi i o‖ ^ 2 ≤ (K * Real.sqrt (k + 1 : ℝ)) ^ 2 := by
      filter_upwards [hb i] with o ho
      simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) ho
    exact ⟨hi, (centered_outer_variance_of_bound P (Xi i) (hXi i) hb2).2.1⟩
  · intro t ht
    exact htail P Xi hXi hind hK hiso hb t ht

end NumStability.HDP.Contract.BoundedIsotropicRowsSingularValues

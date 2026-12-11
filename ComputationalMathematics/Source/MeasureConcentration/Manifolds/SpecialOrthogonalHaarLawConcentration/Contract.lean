import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalHaarLawConcentration.Signature
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarLawSubgaussian

/-!
# Concentration on `SO(n)` with sub-Gaussian conclusion: proof

The Haar estimate `OrthogonalHaarLawSubgaussian.chordal_realization_subgaussian`, with
constant `16384 e`, applies to every measurable random matrix with the Haar law. It is used at
the optimal Lipschitz constant, which is attained, including the value zero and the case
`SO(1)`.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NumStability.HDP.Contract.SpecialOrthogonalHaarLawConcentration
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.Metric.LipschitzConstants

/-- The Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

theorem contract : Statement.{u} := by
  refine ⟨16384 * Real.exp 1, by positivity, ?_⟩
  intro n hn Ω _ P _ X hX hLaw f hne
  let K : ℝ≥0 := NNReal.mk (sInf (nonnegativeAdmissible f))
    (sInf_nonnegativeAdmissible_nonneg f hne)
  have hLip : ∀ A B, |f A - f B| ≤ (K : ℝ) * frobeniusDistance n A B := by
    intro A B
    simpa only [Real.dist_eq, frobeniusDistance, K, NNReal.coe_mk] using
      (sInf_mem_nonnegativeAdmissible f hne).2 A B
  exact OrthogonalHaarLawSubgaussian.chordal_realization_subgaussian
    P (Nat.succ_le_iff.mpr hn) X hX hLaw.map_eq f K hLip

end NumStability.HDP.Contract.SpecialOrthogonalHaarLawConcentration

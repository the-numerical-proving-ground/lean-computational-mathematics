import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarLawSubgaussian
import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalProfileTransfer

/-!
# Mean concentration on SO(n) at the optimal Lipschitz constant

The full-law sub-Gaussian bound for the normalized Haar measure gives the canonical
centered ψ₂ profile on SO(n). The observable is realized by the identity map under the
Haar measure, and the Lipschitz constant is the infimum of the nonnegative admissible
constants, which is attained. The metric is the Frobenius metric. No concentration
profile on SO(n) is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped NNReal

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalMeanConcentration

open NumStability.HDP.Metric.LipschitzConstants

/-- The Frobenius distance on the special orthogonal group. -/
local instance soMetric (n : ℕ) : MetricSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soProbability (n : ℕ) : IsProbabilityMeasure (Frobenius.probabilityHaar n) :=
  Frobenius.probabilityHaar_isProbability n

/-- The Haar sub-Gaussian estimate proves the canonical SO(n) mean ψ₂ profile, including
observables with optimal Lipschitz constant zero and the one-point group SO(1). -/
theorem canonicalSO_meanPsiTwoProfile :
    NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.ProfileTransfer.CanonicalSOMeanPsiTwoProfile
      (16384 * Real.exp 1) := by
  intro n hn g hne
  let K : ℝ≥0 := NNReal.mk (sInf (nonnegativeAdmissible g))
    (sInf_nonnegativeAdmissible_nonneg g hne)
  have hLip : ∀ A B, |g A - g B| ≤
      (K : ℝ) * Frobenius.frobeniusDistance n A B := by
    intro A B
    simpa only [Real.dist_eq, Frobenius.frobeniusDistance, K, NNReal.coe_mk] using
      (sInf_mem_nonnegativeAdmissible g hne).2 A B
  have hLaw : (Frobenius.probabilityHaar n).map
      (id : Frobenius.SpecialOrthogonal n → Frobenius.SpecialOrthogonal n) =
      Frobenius.probabilityHaar n := Measure.map_id
  exact OrthogonalHaarLawSubgaussian.chordal_realization_subgaussian
    (Frobenius.probabilityHaar n) (Nat.succ_le_iff.mpr hn) id measurable_id hLaw g K hLip

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalMeanConcentration

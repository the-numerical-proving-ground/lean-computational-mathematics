import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterTailMeasure.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterEntrywiseExpectation.Contract

/-!
# Proof of the Ahlswede–Winter bound with the tail probability as a measure

A probability measure is finite, so the real-valued bound with entrywise expectations
transfers to the measure of the tail event through `ENNReal.ofReal` and `ENNReal.toReal`.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.AhlswedeWinterTailMeasure

theorem contract : Statement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym hind hmean hbound t ht
  obtain ⟨hzero, hnonzero⟩ :=
    AhlswedeWinterEntrywiseExpectation.contract.{u} n N hn Ω μ X K hm hsym hind hmean hbound t ht
  let A : Set Ω := {ω | t ≤ NumStability.realMatrixCoordinateOperatorNorm (∑ i, X i ω)}
  refine ⟨?_, ?_⟩
  · intro hD
    obtain ⟨htzero, htpos⟩ := hzero hD
    refine ⟨?_, ?_⟩
    · intro ht0
      exact (ENNReal.toReal_eq_one_iff (μ A)).mp (htzero ht0)
    · intro ht0
      change μ A = 0
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
      change ENNReal.ofReal (μ.real A) = 0
      rw [htpos ht0, ENNReal.ofReal_zero]
  · intro hD
    change μ A ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal (hnonzero hD)

end NumStability.HDP.Contract.AhlswedeWinterTailMeasure

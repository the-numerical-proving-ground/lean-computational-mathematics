import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.MedianExistence.Signature
import ComputationalMathematics.HDP.Scalar.Median

/-!
# Proof of the existence of medians

Every measurable real random variable on a probability space has a median, both
closed events having probability at least one half. The general existence result
for medians needs no integrability or moment assumption; its real-valued
probabilities are converted to values in `[0, ∞]`. Uniqueness is not claimed.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.MedianExistence

/-- Every measurable real random variable has a median. -/
theorem exists_median : Statement.{u} := by
  intro Ω _ P _ Y hY
  obtain ⟨M, hleft, hright⟩ := NumStability.HDP.Scalar.exists_median_of_measurable P hY
  refine ⟨M, ?_, ?_⟩
  · have h := ENNReal.ofReal_le_of_le_toReal hleft
    norm_num [ENNReal.ofReal_div_of_pos] at h ⊢
    exact h
  · have h := ENNReal.ofReal_le_of_le_toReal hright
    norm_num [ENNReal.ofReal_div_of_pos] at h ⊢
    exact h

end NumStability.HDP.Contract.MedianExistence

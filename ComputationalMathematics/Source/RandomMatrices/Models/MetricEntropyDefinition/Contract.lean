import ComputationalMathematics.HDP.Metric.Entropy

/-!
# Metric-entropy definition
-/

open Set
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract

/-- the metric entropy is the base-two logarithm of
the covering number. -/
theorem metric_entropy_definition
    {T : Type*} [PseudoEMetricSpace T] (K : Set T) (ε : ℝ≥0) :
    NumStability.HDP.Metric.metricEntropy K ε =
      ENNReal.log (Metric.coveringNumber ε K).toENNReal / ENNReal.log 2 := rfl

end NumStability.HDP.Contract

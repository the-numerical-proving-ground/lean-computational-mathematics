import Mathlib.InformationTheory.Hamming

/-!
# Dependent Hamming Metric specification

Source-correspondence contract verifying that Hamming distance is a metric.
-/

open Finset

namespace NumStability.HDP.Contract

/--  the Hamming
distance is a metric. Mathlib proves the stronger alphabet-generic result for
every finite coordinate type. -/
theorem dependent_hamming_metric
    {ι : Type*} (β : ι → Type*) [Fintype ι] [∀ i, DecidableEq (β i)] :
    Nonempty {m : MetricSpace (Hamming β) // m.toDist = Hamming.instDist} ∧
      ∀ x y : ∀ i, β i, hammingDist x y = #{i | x i ≠ y i} := by
  exact ⟨⟨⟨Hamming.instMetricSpace, rfl⟩⟩, fun _ _ ↦ rfl⟩

end NumStability.HDP.Contract

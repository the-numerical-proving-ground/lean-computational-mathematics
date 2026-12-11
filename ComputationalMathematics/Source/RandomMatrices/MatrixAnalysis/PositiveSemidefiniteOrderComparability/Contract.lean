import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.PositiveSemidefiniteOrderComparability.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.OrderDimension

/-!
# Comparability in the positive semidefinite order: proof

The partial-order laws hold in every finite dimension. Totality on symmetric matrices holds
exactly in dimensions zero and one, and explicit incomparable symmetric pairs exist in every
larger dimension.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The partial-order laws of the positive semidefinite order and the classification of
comparability by dimension. -/
theorem positive_semidefinite_order_comparability : positiveSemidefiniteOrderComparabilityStatement := by
  intro n
  obtain ⟨hr,ha,ht⟩ := rawLE_partial_order_laws n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X _
    exact hr X
  · intro X Y _ _ hXY hYX
    exact ha X Y hXY hYX
  · intro X Y Z _ _ _ hXY hYZ
    exact ht X Y Z hXY hYZ
  · exact total_on_symmetric_iff_dimension_le_one n
  · exact fun hn => exists_incomparable_symmetric_of_two_le hn
end NumStability.HDP.Contract

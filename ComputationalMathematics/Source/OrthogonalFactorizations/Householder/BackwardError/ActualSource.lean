import ComputationalMathematics.Source.LeastSquares.RankDeficiency.PivotedQR.ActualAssembly

/-!
# Canonical actual-source exports

The bare-`FPModel`, source-constructed, fully swap-aware implementation proof
was originally assembled while developing. These
exports make that route discoverable under its source theorem: no
`StageDataReady`, `StrongStageModel`, row-policy, or target-bearing local
budget is assumed.
-/

namespace NumStability

namespace PivotedHouseholderQRRowwiseBackwardError

/-- The actual source-constructed pivoted stored-QR trace produces the
rowwise backward-error certificate. -/
alias sourceConstructed_actual_rowwise_backward_error :=
  RowWeightedLeastSquares.fl_sourceConstructedPivotedStoredQR_actual_rowwise_backward_error

/-- The actual source-constructed pivoted stored-QR trace, with the explicit
numerical compression guard, yields the final linear-rate
bound. -/
alias sourceConstructed_actual_closed_linearRate :=
  RowWeightedLeastSquares.householderQRSourceConstructed_actual_closed_linearRate

end PivotedHouseholderQRRowwiseBackwardError

end NumStability

import ComputationalMathematics.Source.ErrorCorrection.PackingBounds.GilbertVarshamovLowerAndUpperBounds.Contract
import ComputationalMathematics.Source.ErrorCorrection.PackingBounds.GilbertVarshamovLowerAndUpperBounds.CorrectedTarget

namespace NumStability.HDP.Verification

/-- Expose the retained proof together with its independently audited frozen target. -/
theorem gilbertVarshamovPackingBounds : NumStability.HDP.GilbertVarshamovBounds.correctedTarget :=
  @NumStability.HDP.Contract.gilbert_varshamov_lower_and_upper_bounds_corrected

end NumStability.HDP.Verification

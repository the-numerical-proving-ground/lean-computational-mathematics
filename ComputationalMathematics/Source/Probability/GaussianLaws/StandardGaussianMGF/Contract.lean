import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable forwarding declaration for the standard-normal MGF. -/

noncomputable section

open MeasureTheory
open ProbabilityTheory

namespace NumStability.HDP.Contract

theorem standard_gaussian_mgf (lam : ℝ) :
    ∫ x, Real.exp (lam * x) ∂(gaussianReal 0 1) =
      Real.exp (lam ^ 2 / 2) :=
  NumStability.HDP.Scalar.SubGaussian.standardNormalMGF lam

end NumStability.HDP.Contract
